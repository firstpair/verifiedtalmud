import VerifiedTalmud.Catalog
/-! 3:6:3. The first flag marks a deer bought with tithe money, the second that it is treated like a dedication for Temple upkeep. Rebbi Yose here is taken as Rabbi Yose bar Zevida, following the project’s convention for the Amoraic Rebbi Yose of the Jerusalem Talmud; the identification is assumed. Standing the animal and appraising it are two procedures. -/
namespace Talmud.DeerAppraisedLikeUpkeepDedications
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "צְבִי", "עָשׂוּ", "כְקָדְשֵׁי", "בֶדֶק", "הַבַּיִת", "לִטְעוֹן", "הַעֲמָדָה", "וְהַעֲרָכָה."]

abbrev needsStanding (deer treatedAsUpkeep : Bool) := deer && treatedAsUpkeep
abbrev procedures (standing appraisal : Nat) := standing + appraisal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 0).take 5 = ["רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 4 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן", "צְבִי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["צְבִי", "עָשׂוּ", "כְקָדְשֵׁי", "בֶדֶק", "הַבַּיִת"]) ∧
    (needsStanding true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (s a : Nat) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 3 = ["לִטְעוֹן", "הַעֲמָדָה", "וְהַעֲרָכָה."]) ∧
    (s = 1 → a = 1 → procedures s a = 2) := by
  refine ⟨by decide, ?_⟩
  unfold procedures
  omega

end Talmud.DeerAppraisedLikeUpkeepDedications
