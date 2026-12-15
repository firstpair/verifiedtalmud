import VerifiedTalmud.Catalog
/-! 2:11:1. Restrict this first comparison to the reporter himself under the opening rule. Compare the two first-person reports. Distinguish permission to remarry someone else from permission to marry this reporter. -/
namespace Talmud.TheReporterAndTheWidowsRemarriage
open Catalog

def words : List String := ["משנה:", "הַמֵּבִיא", "גֵט", "מִמְּדִינַת", "הַיָּם", "וְאָמַר", "בְּפָנַי", "נִכְתַּב", "וּבְפָנַי", "נֶחְתַּם", "לֹא", "יִשָּׂא", "אֶת", "אִשְׁתּוֹ.", "מֵת", "הֲרַגְתִּיו", "אוֹ", "הֲרַגְנוּהוּ", "לֹא", "יִשָּׂא", "אֶת", "אִשְׁתּוֹ.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "הֲרַגְתִּיו", "לֹא", "תִינָּשֵׂא", "אִשְׁתּוֹ", "הֲרַגְנוּהוּ", "תִּינָּשֵׂא", "אִשְׁתּוֹ."]

inductive Report where | death | single | plural deriving DecidableEq
open Report
abbrev reporterMayMarry (_r : Report) := false
abbrev yehudaAllows (joint : Bool) := joint

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 8 = ["מֵת", "הֲרַגְתִּיו", "אוֹ", "הֲרַגְנוּהוּ", "לֹא", "יִשָּׂא", "אֶת", "אִשְׁתּוֹ."]) ∧
    (reporterMayMarry death = false ∧ reporterMayMarry single = false ∧ reporterMayMarry plural = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 10 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "הֲרַגְתִּיו", "לֹא", "תִינָּשֵׂא", "אִשְׁתּוֹ", "הֲרַגְנוּהוּ", "תִּינָּשֵׂא", "אִשְׁתּוֹ."]) ∧
    (yehudaAllows j ≠ reporterMayMarry plural ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.TheReporterAndTheWidowsRemarriage
