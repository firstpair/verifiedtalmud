import VerifiedTalmud.Catalog
/-! 19b:22. The flags record what the priest still lacks. Rav Aḥa bar Yaakov derives that the second sanctification is done when already dressed. The verse is read to exclude him. -/
namespace Talmud.SecondSanctificationDressed
open Catalog

def words : List String := ["אביאה", "ריקנית", "הא", "כתיב", "לשרת", "אלא", "בגשתם", "מיבעי", "ליה", "לכדרב", "אחא", "בר", "יעקב", "דאמר", "רב", "אחא", "בר", "יעקב", "הכל", "מודים", "בקידוש", "שני", "כשהוא", "לבוש", "מקדש", "דאמר", "קרא", "או", "בגשתם", "מי", "שאינו", "מחוסר", "אלא", "גישה", "בלבד", "יצא", "זה", "שמחוסר", "לבישה", "וגישה"]

abbrev onlyApproach (lacksDress lacksApproach : Bool) := !lacksDress && lacksApproach

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 10).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 29).take 6 = ["מי", "שאינו", "מחוסר", "אלא", "גישה", "בלבד"]) ∧
    (onlyApproach d true = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 35).take 5 = ["יצא", "זה", "שמחוסר", "לבישה", "וגישה"]) ∧
    (onlyApproach true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SecondSanctificationDressed
