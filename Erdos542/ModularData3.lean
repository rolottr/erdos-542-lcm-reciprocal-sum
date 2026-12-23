module

public import Erdos542.ModularData1
public import Erdos542.ModularData2

@[expose] public section

namespace Erdos542Proof.Mod120

theorem sweep1_all_ok : runSweepBoth 1 12896 0 0 = some (100599534316, 100599612344) :=
  runSweepBoth_add 1 6464 6432 _ _ _ _ _ _ sweep1_part1_ok sweep1_part2_ok

lemma sweep_g2_c0 : runSweepLo 2 1 64 (0) = some (123947877156) := by decide
lemma sweep_g2_c1 : runSweepLo 2 65 64 (123947877156) = some (125970674486) := by decide
lemma sweep_g2_c2 : runSweepLo 2 129 64 (125970674486) = some (125936210436) := by decide
lemma sweep_g2_c3 : runSweepLo 2 193 64 (125936210436) = some (125471117448) := by decide
lemma sweep_g2_c4 : runSweepLo 2 257 56 (125471117448) = some (125115997840) := by decide
theorem sweep_g2_ok : runSweepLo 2 1 312 0 = some (125115997840) := by
  have h := sweep_g2_c0
  have h := runSweepLo_add 2 1 64 64 _ _ _ h sweep_g2_c1
  have h := runSweepLo_add 2 1 128 64 _ _ _ h sweep_g2_c2
  have h := runSweepLo_add 2 1 192 64 _ _ _ h sweep_g2_c3
  have h := runSweepLo_add 2 1 256 56 _ _ _ h sweep_g2_c4
  exact h

lemma sweep_g3_c0 : runSweepLo 3 1 64 (0) = some (107993103355) := by decide
lemma sweep_g3_c1 : runSweepLo 3 65 64 (107993103355) = some (109401943327) := by decide
lemma sweep_g3_c2 : runSweepLo 3 129 64 (109401943327) = some (109457069446) := by decide
lemma sweep_g3_c3 : runSweepLo 3 193 64 (109457069446) = some (110502936796) := by decide
lemma sweep_g3_c4 : runSweepLo 3 257 64 (110502936796) = some (110500971472) := by decide
lemma sweep_g3_c5 : runSweepLo 3 321 64 (110500971472) = some (110271055068) := by decide
lemma sweep_g3_c6 : runSweepLo 3 385 64 (110271055068) = some (109946371059) := by decide
lemma sweep_g3_c7 : runSweepLo 3 449 64 (109946371059) = some (109909842233) := by decide
lemma sweep_g3_c8 : runSweepLo 3 513 64 (109909842233) = some (109667950710) := by decide
lemma sweep_g3_c9 : runSweepLo 3 577 64 (109667950710) = some (109983305966) := by decide
lemma sweep_g3_c10 : runSweepLo 3 641 64 (109983305966) = some (110139109413) := by decide
lemma sweep_g3_c11 : runSweepLo 3 705 56 (110139109413) = some (110063524809) := by decide
theorem sweep_g3_ok : runSweepLo 3 1 760 0 = some (110063524809) := by
  have h := sweep_g3_c0
  have h := runSweepLo_add 3 1 64 64 _ _ _ h sweep_g3_c1
  have h := runSweepLo_add 3 1 128 64 _ _ _ h sweep_g3_c2
  have h := runSweepLo_add 3 1 192 64 _ _ _ h sweep_g3_c3
  have h := runSweepLo_add 3 1 256 64 _ _ _ h sweep_g3_c4
  have h := runSweepLo_add 3 1 320 64 _ _ _ h sweep_g3_c5
  have h := runSweepLo_add 3 1 384 64 _ _ _ h sweep_g3_c6
  have h := runSweepLo_add 3 1 448 64 _ _ _ h sweep_g3_c7
  have h := runSweepLo_add 3 1 512 64 _ _ _ h sweep_g3_c8
  have h := runSweepLo_add 3 1 576 64 _ _ _ h sweep_g3_c9
  have h := runSweepLo_add 3 1 640 64 _ _ _ h sweep_g3_c10
  have h := runSweepLo_add 3 1 704 56 _ _ _ h sweep_g3_c11
  exact h

lemma sweep_g4_c0 : runSweepLo 4 1 64 (0) = some (120367688997) := by decide
lemma sweep_g4_c1 : runSweepLo 4 65 64 (120367688997) = some (122615814943) := by decide
lemma sweep_g4_c2 : runSweepLo 4 129 64 (122615814943) = some (121534565706) := by decide
lemma sweep_g4_c3 : runSweepLo 4 193 64 (121534565706) = some (121619404382) := by decide
lemma sweep_g4_c4 : runSweepLo 4 257 64 (121619404382) = some (122961694632) := by decide
lemma sweep_g4_c5 : runSweepLo 4 321 19 (122961694632) = some (123252305662) := by decide
theorem sweep_g4_ok : runSweepLo 4 1 339 0 = some (123252305662) := by
  have h := sweep_g4_c0
  have h := runSweepLo_add 4 1 64 64 _ _ _ h sweep_g4_c1
  have h := runSweepLo_add 4 1 128 64 _ _ _ h sweep_g4_c2
  have h := runSweepLo_add 4 1 192 64 _ _ _ h sweep_g4_c3
  have h := runSweepLo_add 4 1 256 64 _ _ _ h sweep_g4_c4
  have h := runSweepLo_add 4 1 320 19 _ _ _ h sweep_g4_c5
  exact h

lemma sweep_g5_c0 : runSweepLo 5 1 64 (0) = some (109253615589) := by decide
lemma sweep_g5_c1 : runSweepLo 5 65 64 (109253615589) = some (109094789390) := by decide
lemma sweep_g5_c2 : runSweepLo 5 129 64 (109094789390) = some (108576071789) := by decide
lemma sweep_g5_c3 : runSweepLo 5 193 64 (108576071789) = some (109028014069) := by decide
lemma sweep_g5_c4 : runSweepLo 5 257 64 (109028014069) = some (108448354784) := by decide
lemma sweep_g5_c5 : runSweepLo 5 321 64 (108448354784) = some (109009549427) := by decide
lemma sweep_g5_c6 : runSweepLo 5 385 64 (109009549427) = some (108864749658) := by decide
lemma sweep_g5_c7 : runSweepLo 5 449 64 (108864749658) = some (108654096850) := by decide
lemma sweep_g5_c8 : runSweepLo 5 513 64 (108654096850) = some (108875163315) := by decide
lemma sweep_g5_c9 : runSweepLo 5 577 64 (108875163315) = some (109264160863) := by decide
lemma sweep_g5_c10 : runSweepLo 5 641 64 (109264160863) = some (108722275868) := by decide
lemma sweep_g5_c11 : runSweepLo 5 705 64 (108722275868) = some (109023264150) := by decide
lemma sweep_g5_c12 : runSweepLo 5 769 64 (109023264150) = some (109166149391) := by decide
lemma sweep_g5_c13 : runSweepLo 5 833 7 (109166149391) = some (109091593886) := by decide
theorem sweep_g5_ok : runSweepLo 5 1 839 0 = some (109091593886) := by
  have h := sweep_g5_c0
  have h := runSweepLo_add 5 1 64 64 _ _ _ h sweep_g5_c1
  have h := runSweepLo_add 5 1 128 64 _ _ _ h sweep_g5_c2
  have h := runSweepLo_add 5 1 192 64 _ _ _ h sweep_g5_c3
  have h := runSweepLo_add 5 1 256 64 _ _ _ h sweep_g5_c4
  have h := runSweepLo_add 5 1 320 64 _ _ _ h sweep_g5_c5
  have h := runSweepLo_add 5 1 384 64 _ _ _ h sweep_g5_c6
  have h := runSweepLo_add 5 1 448 64 _ _ _ h sweep_g5_c7
  have h := runSweepLo_add 5 1 512 64 _ _ _ h sweep_g5_c8
  have h := runSweepLo_add 5 1 576 64 _ _ _ h sweep_g5_c9
  have h := runSweepLo_add 5 1 640 64 _ _ _ h sweep_g5_c10
  have h := runSweepLo_add 5 1 704 64 _ _ _ h sweep_g5_c11
  have h := runSweepLo_add 5 1 768 64 _ _ _ h sweep_g5_c12
  have h := runSweepLo_add 5 1 832 7 _ _ _ h sweep_g5_c13
  exact h

lemma sweep_g6_c0 : runSweepLo 6 1 64 (0) = some (131121668124) := by decide
lemma sweep_g6_c1 : runSweepLo 6 65 64 (131121668124) = some (135191699326) := by decide
lemma sweep_g6_c2 : runSweepLo 6 129 64 (135191699326) = some (134357855616) := by decide
lemma sweep_g6_c3 : runSweepLo 6 193 33 (134357855616) = some (134549988445) := by decide
theorem sweep_g6_ok : runSweepLo 6 1 225 0 = some (134549988445) := by
  have h := sweep_g6_c0
  have h := runSweepLo_add 6 1 64 64 _ _ _ h sweep_g6_c1
  have h := runSweepLo_add 6 1 128 64 _ _ _ h sweep_g6_c2
  have h := runSweepLo_add 6 1 192 33 _ _ _ h sweep_g6_c3
  exact h

lemma sweep_g8_c0 : runSweepLo 8 1 64 (0) = some (116776110008) := by decide
lemma sweep_g8_c1 : runSweepLo 8 65 64 (116776110008) = some (117446202032) := by decide
lemma sweep_g8_c2 : runSweepLo 8 129 64 (117446202032) = some (119041201526) := by decide
lemma sweep_g8_c3 : runSweepLo 8 193 64 (119041201526) = some (118368967777) := by decide
lemma sweep_g8_c4 : runSweepLo 8 257 64 (118368967777) = some (119240877903) := by decide
lemma sweep_g8_c5 : runSweepLo 8 321 64 (119240877903) = some (118876649263) := by decide
lemma sweep_g8_c6 : runSweepLo 8 385 14 (118876649263) = some (119225086125) := by decide
theorem sweep_g8_ok : runSweepLo 8 1 398 0 = some (119225086125) := by
  have h := sweep_g8_c0
  have h := runSweepLo_add 8 1 64 64 _ _ _ h sweep_g8_c1
  have h := runSweepLo_add 8 1 128 64 _ _ _ h sweep_g8_c2
  have h := runSweepLo_add 8 1 192 64 _ _ _ h sweep_g8_c3
  have h := runSweepLo_add 8 1 256 64 _ _ _ h sweep_g8_c4
  have h := runSweepLo_add 8 1 320 64 _ _ _ h sweep_g8_c5
  have h := runSweepLo_add 8 1 384 14 _ _ _ h sweep_g8_c6
  exact h

lemma sweep_g10_c0 : runSweepLo 10 1 64 (0) = some (136980274036) := by decide
lemma sweep_g10_c1 : runSweepLo 10 65 64 (136980274036) = some (138567664563) := by decide
lemma sweep_g10_c2 : runSweepLo 10 129 64 (138567664563) = some (138437680568) := by decide
lemma sweep_g10_c3 : runSweepLo 10 193 7 (138437680568) = some (137783123248) := by decide
theorem sweep_g10_ok : runSweepLo 10 1 199 0 = some (137783123248) := by
  have h := sweep_g10_c0
  have h := runSweepLo_add 10 1 64 64 _ _ _ h sweep_g10_c1
  have h := runSweepLo_add 10 1 128 64 _ _ _ h sweep_g10_c2
  have h := runSweepLo_add 10 1 192 7 _ _ _ h sweep_g10_c3
  exact h

lemma sweep_g12_c0 : runSweepLo 12 1 64 (0) = some (125769644216) := by decide
lemma sweep_g12_c1 : runSweepLo 12 65 64 (125769644216) = some (125289524012) := by decide
lemma sweep_g12_c2 : runSweepLo 12 129 64 (125289524012) = some (126444318447) := by decide
lemma sweep_g12_c3 : runSweepLo 12 193 64 (126444318447) = some (126057802386) := by decide
lemma sweep_g12_c4 : runSweepLo 12 257 31 (126057802386) = some (126855515277) := by decide
theorem sweep_g12_ok : runSweepLo 12 1 287 0 = some (126855515277) := by
  have h := sweep_g12_c0
  have h := runSweepLo_add 12 1 64 64 _ _ _ h sweep_g12_c1
  have h := runSweepLo_add 12 1 128 64 _ _ _ h sweep_g12_c2
  have h := runSweepLo_add 12 1 192 64 _ _ _ h sweep_g12_c3
  have h := runSweepLo_add 12 1 256 31 _ _ _ h sweep_g12_c4
  exact h

lemma sweep_g15_c0 : runSweepLo 15 1 64 (0) = some (120282921291) := by decide
lemma sweep_g15_c1 : runSweepLo 15 65 64 (120282921291) = some (119049085364) := by decide
lemma sweep_g15_c2 : runSweepLo 15 129 64 (119049085364) = some (119421421904) := by decide
lemma sweep_g15_c3 : runSweepLo 15 193 64 (119421421904) = some (120079901961) := by decide
lemma sweep_g15_c4 : runSweepLo 15 257 64 (120079901961) = some (119547330228) := by decide
lemma sweep_g15_c5 : runSweepLo 15 321 64 (119547330228) = some (119619258723) := by decide
theorem sweep_g15_ok : runSweepLo 15 1 384 0 = some (119619258723) := by
  have h := sweep_g15_c0
  have h := runSweepLo_add 15 1 64 64 _ _ _ h sweep_g15_c1
  have h := runSweepLo_add 15 1 128 64 _ _ _ h sweep_g15_c2
  have h := runSweepLo_add 15 1 192 64 _ _ _ h sweep_g15_c3
  have h := runSweepLo_add 15 1 256 64 _ _ _ h sweep_g15_c4
  have h := runSweepLo_add 15 1 320 64 _ _ _ h sweep_g15_c5
  exact h

lemma sweep_g20_c0 : runSweepLo 20 1 64 (0) = some (132878925116) := by decide
lemma sweep_g20_c1 : runSweepLo 20 65 64 (132878925116) = some (131542161160) := by decide
lemma sweep_g20_c2 : runSweepLo 20 129 64 (131542161160) = some (133196834384) := by decide
lemma sweep_g20_c3 : runSweepLo 20 193 38 (133196834384) = some (131545900840) := by decide
theorem sweep_g20_ok : runSweepLo 20 1 230 0 = some (131545900840) := by
  have h := sweep_g20_c0
  have h := runSweepLo_add 20 1 64 64 _ _ _ h sweep_g20_c1
  have h := runSweepLo_add 20 1 128 64 _ _ _ h sweep_g20_c2
  have h := runSweepLo_add 20 1 192 38 _ _ _ h sweep_g20_c3
  exact h

lemma sweep_g24_c0 : runSweepLo 24 1 64 (0) = some (116375245943) := by decide
lemma sweep_g24_c1 : runSweepLo 24 65 64 (116375245943) = some (117964106530) := by decide
lemma sweep_g24_c2 : runSweepLo 24 129 64 (117964106530) = some (117900391896) := by decide
lemma sweep_g24_c3 : runSweepLo 24 193 64 (117900391896) = some (118365412385) := by decide
lemma sweep_g24_c4 : runSweepLo 24 257 64 (118365412385) = some (118248284274) := by decide
lemma sweep_g24_c5 : runSweepLo 24 321 64 (118248284274) = some (118194351773) := by decide
lemma sweep_g24_c6 : runSweepLo 24 385 23 (118194351773) = some (118570028541) := by decide
theorem sweep_g24_ok : runSweepLo 24 1 407 0 = some (118570028541) := by
  have h := sweep_g24_c0
  have h := runSweepLo_add 24 1 64 64 _ _ _ h sweep_g24_c1
  have h := runSweepLo_add 24 1 128 64 _ _ _ h sweep_g24_c2
  have h := runSweepLo_add 24 1 192 64 _ _ _ h sweep_g24_c3
  have h := runSweepLo_add 24 1 256 64 _ _ _ h sweep_g24_c4
  have h := runSweepLo_add 24 1 320 64 _ _ _ h sweep_g24_c5
  have h := runSweepLo_add 24 1 384 23 _ _ _ h sweep_g24_c6
  exact h

lemma sweep_g30_c0 : runSweepLo 30 1 64 (0) = some (146685494554) := by decide
lemma sweep_g30_c1 : runSweepLo 30 65 64 (146685494554) = some (149581995953) := by decide
lemma sweep_g30_c2 : runSweepLo 30 129 25 (149581995953) = some (148211645786) := by decide
theorem sweep_g30_ok : runSweepLo 30 1 153 0 = some (148211645786) := by
  have h := sweep_g30_c0
  have h := runSweepLo_add 30 1 64 64 _ _ _ h sweep_g30_c1
  have h := runSweepLo_add 30 1 128 25 _ _ _ h sweep_g30_c2
  exact h

lemma sweep_g40_c0 : runSweepLo 40 1 64 (0) = some (116608942001) := by decide
lemma sweep_g40_c1 : runSweepLo 40 65 64 (116608942001) = some (117555427505) := by decide
lemma sweep_g40_c2 : runSweepLo 40 129 64 (117555427505) = some (117435252832) := by decide
lemma sweep_g40_c3 : runSweepLo 40 193 64 (117435252832) = some (117346280746) := by decide
lemma sweep_g40_c4 : runSweepLo 40 257 64 (117346280746) = some (117738624661) := by decide
lemma sweep_g40_c5 : runSweepLo 40 321 64 (117738624661) = some (117883356800) := by decide
lemma sweep_g40_c6 : runSweepLo 40 385 35 (117883356800) = some (118065791253) := by decide
theorem sweep_g40_ok : runSweepLo 40 1 419 0 = some (118065791253) := by
  have h := sweep_g40_c0
  have h := runSweepLo_add 40 1 64 64 _ _ _ h sweep_g40_c1
  have h := runSweepLo_add 40 1 128 64 _ _ _ h sweep_g40_c2
  have h := runSweepLo_add 40 1 192 64 _ _ _ h sweep_g40_c3
  have h := runSweepLo_add 40 1 256 64 _ _ _ h sweep_g40_c4
  have h := runSweepLo_add 40 1 320 64 _ _ _ h sweep_g40_c5
  have h := runSweepLo_add 40 1 384 35 _ _ _ h sweep_g40_c6
  exact h

lemma sweep_g60_c0 : runSweepLo 60 1 64 (0) = some (134386395295) := by decide
lemma sweep_g60_c1 : runSweepLo 60 65 64 (134386395295) = some (134940814929) := by decide
lemma sweep_g60_c2 : runSweepLo 60 129 64 (134940814929) = some (136660895058) := by decide
lemma sweep_g60_c3 : runSweepLo 60 193 14 (136660895058) = some (135762045822) := by decide
theorem sweep_g60_ok : runSweepLo 60 1 206 0 = some (135762045822) := by
  have h := sweep_g60_c0
  have h := runSweepLo_add 60 1 64 64 _ _ _ h sweep_g60_c1
  have h := runSweepLo_add 60 1 128 64 _ _ _ h sweep_g60_c2
  have h := runSweepLo_add 60 1 192 14 _ _ _ h sweep_g60_c3
  exact h

lemma sweep_g120_c0 : runSweepLo 120 1 64 (0) = some (114402302961) := by decide
lemma sweep_g120_c1 : runSweepLo 120 65 64 (114402302961) = some (114949052207) := by decide
lemma sweep_g120_c2 : runSweepLo 120 129 64 (114949052207) = some (115236138839) := by decide
lemma sweep_g120_c3 : runSweepLo 120 193 64 (115236138839) = some (115010561539) := by decide
lemma sweep_g120_c4 : runSweepLo 120 257 64 (115010561539) = some (115368285226) := by decide
lemma sweep_g120_c5 : runSweepLo 120 321 64 (115368285226) = some (115442492938) := by decide
lemma sweep_g120_c6 : runSweepLo 120 385 64 (115442492938) = some (115283797233) := by decide
lemma sweep_g120_c7 : runSweepLo 120 449 33 (115283797233) = some (115470844196) := by decide
theorem sweep_g120_ok : runSweepLo 120 1 481 0 = some (115470844196) := by
  have h := sweep_g120_c0
  have h := runSweepLo_add 120 1 64 64 _ _ _ h sweep_g120_c1
  have h := runSweepLo_add 120 1 128 64 _ _ _ h sweep_g120_c2
  have h := runSweepLo_add 120 1 192 64 _ _ _ h sweep_g120_c3
  have h := runSweepLo_add 120 1 256 64 _ _ _ h sweep_g120_c4
  have h := runSweepLo_add 120 1 320 64 _ _ _ h sweep_g120_c5
  have h := runSweepLo_add 120 1 384 64 _ _ _ h sweep_g120_c6
  have h := runSweepLo_add 120 1 448 33 _ _ _ h sweep_g120_c7
  exact h

end Erdos542Proof.Mod120

end
