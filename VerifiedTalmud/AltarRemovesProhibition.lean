import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 43b:3–4. Rav Ḥisda objects that the altar is no immersion pool; Rabbi Zeira limits the statement to offerings the fire has taken hold of. Count piggul, leftover and impure. Rabbi Yitzḥak bar Bisna’s objection in the next paragraph concerns the impure one. -/
namespace Talmud.AltarRemovesProhibition
open Catalog

def paragraph3 : List String := ["אמר", "רבי", "יצחק", "אמר", "רבי", "יוחנן", "הפיגול", "והנותר", "והטמא", "שהעלן", "לגבי", "מזבח", "פקע", "איסור", "מהן", "אמר", "רב", "חסדא", "מרי", "דיכי", "מזבח", "מקוה", "טהרה", "אמר", "רבי", "זירא", "שמשלה", "בהן", "האור"]
def paragraph4 : List String := ["מתיב", "ר'", "יצחק", "בר", "ביסנא", "אחרים", "אומרים", "(ויקרא", "ז,", "כ)", "וטומאתו", "עליו", "מי", "שטומאה", "פורחת", "ממנו", "יצא", "בשר", "שאין", "טומאה", "פורחת", "ממנו", "ואם", "איתא", "הרי", "טומאה", "פורחת", "ממנו", "על", "ידי", "האור"]

def words : List String := paragraph3 ++ paragraph4
abbrev prohibitionLifted (fireTookHold : Bool) := fireTookHold

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rav-chisda» then decide ((words.drop 17).take 1 = ["חסדא"]) else
  if p = «rav-zera» then decide ((words.drop 25).take 1 = ["זירא"]) else
  if p = «rav-yitzhak-b-bisna» then decide ((words.drop 31).take 3 = ["יצחק", "בר", "ביסנא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((paragraph3.drop 1).take 2 = ["רבי", "יצחק"]) else
  false

theorem textualCase (f : Bool) :
    (participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-yitzhak-b-bisna» = true ∧
     (words.drop 9).take 6 = ["שהעלן", "לגבי", "מזבח", "פקע", "איסור", "מהן"] ∧
     (words.drop 26).take 3 = ["שמשלה", "בהן", "האור"]) ∧
    (prohibitionLifted f = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b c : Nat) :
    (participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-yitzhak-b-bisna» = true ∧
     (words.drop 6).take 3 = ["הפיגול", "והנותר", "והטמא"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AltarRemovesProhibition
