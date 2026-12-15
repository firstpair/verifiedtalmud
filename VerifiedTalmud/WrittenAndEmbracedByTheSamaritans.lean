import VerifiedTalmud.Catalog
/-! 4a:15. Restrict attention to written commandments in the comparison of the first tanna and Rabban Shimon ben Gamliel. The first tanna accepts the written basis alone. The second requires evidence of adoption as well. -/
namespace Talmud.WrittenAndEmbracedByTheSamaritans
open Catalog

def words : List String := ["רשב\"ג", "אומר", "כל", "מצוה", "שהחזיקו", "בה", "כותים", "הרבה", "מדקדקין", "בה", "יותר", "מישראל", "היינו", "ת\"ק", "איכא", "בינייהו", "דכתיבא", "ולא", "אחזיקו", "בה", "ת\"ק", "סבר", "כיון", "דכתיבא", "אע\"ג", "דלא", "אחזיקו", "בה", "ורשב\"ג", "סבר", "אי", "אחזוק", "אין", "אי", "לא", "אחזוק", "לא"]

abbrev rely (requireAdoption adopted : Bool) := !requireAdoption || adopted

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 7 = ["רשב\"ג", "אומר", "כל", "מצוה", "שהחזיקו", "בה", "כותים"] ∧
     (words.drop 12).take 2 = ["היינו", "ת\"ק"]) ∧
    (rely r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 6 = ["איכא", "בינייהו", "דכתיבא", "ולא", "אחזיקו", "בה"] ∧
     (words.drop 28).take 9 = ["ורשב\"ג", "סבר", "אי", "אחזוק", "אין", "אי", "לא", "אחזוק", "לא"]) ∧
    (rely false a ≠ rely true a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WrittenAndEmbracedByTheSamaritans
