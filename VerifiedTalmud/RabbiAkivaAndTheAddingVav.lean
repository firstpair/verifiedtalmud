import VerifiedTalmud.Catalog
/-! 22b:9–10. The first flag marks a vav that adds to the earlier passage, the second a verbal analogy applied to half a matter. The Rabbis hold there is no analogy for half a matter, so without the vav nothing links the passages. The flags are as before. Rabbi Akiva reads “and if anyone sin” (Leviticus 5:17): the vav adds to the first passage, and the earlier passage is learned from the later, with no need for a half analogy. -/
namespace Talmud.RabbiAkivaAndTheAddingVav
open Catalog

def paragraph9 : List String := ["ורבנן", "סברי", "אין", "גזירה", "שוה", "למחצה", "מכלל", "דר'", "עקיבא", "סבר", "יש", "גזירה", "שוה", "למחצה", "אלא", "דכולי", "עלמא", "אין", "גזירה", "שוה", "למחצה"]
def paragraph10 : List String := ["אלא", "היינו", "טעמא", "דר\"ע", "דאמר", "קרא", "ואם", "נפש", "וי\"ו", "מוסיף", "על", "ענין", "ראשון", "וילמד", "עליון", "מתחתון"]

def words : List String := paragraph9 ++ paragraph10
abbrev bothPassagesLinked (vavAdds halfAnalogy : Bool) : Bool := vavAdds || halfAnalogy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 8).take 1 = ["עקיבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 6 = ["ורבנן", "סברי", "אין", "גזירה", "שוה", "למחצה"]) ∧
    (bothPassagesLinked v false = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 34).take 3 = ["וילמד", "עליון", "מתחתון"]) ∧
    (bothPassagesLinked true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RabbiAkivaAndTheAddingVav
