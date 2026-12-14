import VerifiedTalmud.Catalog
/-! 38a:8–10. Rabbi Meir needed to state “I have nothing of yours” as the general form; the first flag marks that phrasing. As if he said “I have nothing of yours”, a general statement; the first flag marks Shmuel’s reading. -/
namespace Talmud.NothingOfYoursAsGeneralOrDetail
open Catalog

def paragraph8 : List String := ["ורבי", "יוחנן", "דייק", "ממתניתין", "מדקאמר", "ר'", "מאיר", "שבועה", "שאין", "לכם", "בידי", "כללא", "הוי", "מכלל", "דולא", "לך", "פרטא", "הוי", "דאי", "סלקא", "דעתך", "ולא", "לך", "כללא", "הוה", "אדמשמע", "לן", "שבועה", "שאין", "לכם", "בידי", "נשמעינן", "שבועה", "לא", "לך", "ולא", "לך", "ולא", "לך", "כל", "שכן", "שבועה", "שאין", "לכם", "בידי"]
def paragraph9 : List String := ["ושמואל", "אמר", "כל", "האומר", "ולא", "לך", "כאומר", "שבועה", "שאין", "לכם", "בידי", "דמי"]
def paragraph10 : List String := ["תנן", "לא", "לך", "ולא", "לך", "ולא", "לך", "תני", "לא", "לך"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev isGeneral (noneInMyHand notForYou : Bool) := noneInMyHand || !notForYou
abbrev sameAsNoneInHand (shmuel saysNotForYou : Bool) := shmuel && saysNotForYou

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["ורבי", "יוחנן", "דייק"]) else
  if p = «rabbi-meir» then decide ((words.drop 6).take 3 = ["מאיר", "שבועה", "שאין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 45).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 6 = ["שבועה", "שאין", "לכם", "בידי", "כללא", "הוי"]) ∧
    (isGeneral true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 47).take 10 = ["כל", "האומר", "ולא", "לך", "כאומר", "שבועה", "שאין", "לכם", "בידי", "דמי"]) ∧
    (sameAsNoneInHand true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NothingOfYoursAsGeneralOrDetail
