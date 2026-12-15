import VerifiedTalmud.Catalog
/-! 53a:17–18. Keep the singular agent and the three differently prefixed plurals distinct. The beneficiaries, those subject to judgment and the medium are identified successively as Israel, the Egyptians and water. -/
namespace Talmud.FourRolesInTheAddirHomily
open Catalog

def paragraph17 : List String := ["כיון", "דשמעיה", "דקאמר", "אדיר", "פתח", "ואמר", "יבא", "אדיר", "ויפרע", "לאדירים", "מאדירים", "באדירים"]
def paragraph18 : List String := ["יבא", "אדיר", "זה", "הקדוש", "ברוך", "הוא", "דכתיב", "(תהלים", "צג,", "ד)", "אדיר", "במרום", "ה'", "ויפרע", "לאדירים", "אלו", "ישראל", "שנאמר", "ואדירי", "כל", "חפצי", "בם", "מאדירים", "אלו", "המצרים", "דכתיב", "(שמות", "טו,", "י)", "צללו", "כעופרת", "במים", "אדירים", "באדירים", "אלו", "מים", "שנא'", "(תהלים", "צג,", "ד)", "מקולות", "מים", "רבים", "אדירים", "משברי", "ים"]

def words : List String := paragraph17 ++ paragraph18
abbrev roles60 := ["אדיר","לאדירים","מאדירים","באדירים"]
abbrev gloss60 (word : String) := paragraph18.idxOf word

theorem textualCase  :
    ((words.drop 6).take 6 = ["יבא", "אדיר", "ויפרע", "לאדירים", "מאדירים", "באדירים"]) ∧
    (roles60.Nodup ∧ roles60.length = 4 ∧ roles60.all (fun w => paragraph17.contains w) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 3 = ["לאדירים", "אלו", "ישראל"] ∧
     (words.drop 34).take 3 = ["מאדירים", "אלו", "המצרים"] ∧
     (words.drop 45).take 3 = ["באדירים", "אלו", "מים"]) ∧
    (gloss60 "ישראל" < gloss60 "המצרים" ∧ gloss60 "המצרים" < gloss60 "מים" ∧ gloss60 "מים" < paragraph18.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourRolesInTheAddirHomily
