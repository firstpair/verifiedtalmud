import VerifiedTalmud.Catalog
/-! 72b:8–10. First flag: the husband annuls in person; second: Rabbi Yoshiya’s view. Rabbi Yoshiya reads “her husband shall annul” to exclude an agent. A person’s agent is like himself, so the steward may annul. Rabbi Yonatan here is the Tanna, the colleague of Rabbi Yoshiya. -/
namespace Talmud.StewardCannotAnnulHerVows
open Catalog

def paragraph8 : List String := ["תא", "שמע", "האומר", "לאפוטרופוס", "כל", "נדרים", "שנודרת", "אשתי", "מכאן", "ועד", "שאבא", "ממקום", "פלוני", "הפר", "והפר", "לה", "יכול", "יהו", "מופרין", "תלמוד", "לומר", "(במדבר", "ל,", "יד)", "אישה", "יקימנו", "ואישה", "יפרנו", "דברי", "רבי", "יאשיה"]
def paragraph9 : List String := ["אמר", "לו", "רבי", "יונתן", "מצינו", "בכל", "התורה", "כולה", "שלוחו", "של", "אדם", "כמותו"]
def paragraph10 : List String := ["ואפילו", "רבי", "יאשיה", "לא", "קאמר", "אלא", "משום", "דגזירת", "הכתוב", "הוא", "אישה", "יקימנו", "ואישה", "יפרנו", "אבל", "דכולי", "עלמא", "שלוחו", "של", "אדם", "כמותו", "והא", "לא", "שמיע", "ליה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev annuls (byHusband yoshiyaView : Bool) : Bool := byHusband || !yoshiyaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 28).take 3 = ["דברי", "רבי", "יאשיה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 31).take 4 = ["אמר", "לו", "רבי", "יונתן"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 24).take 7 = ["אישה", "יקימנו", "ואישה", "יפרנו", "דברי", "רבי", "יאשיה"]) ∧
    (annuls false true = false ∧ annuls true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 35).take 8 = ["מצינו", "בכל", "התורה", "כולה", "שלוחו", "של", "אדם", "כמותו"]) ∧
    (annuls false false = true ∧ annuls true y = annuls false false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.StewardCannotAnnulHerVows
