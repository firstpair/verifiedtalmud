import VerifiedTalmud.Catalog
/-! 54b:4–6. Rabbi Eliezer the Great (ben Hyrcanus) reads Genesis 2:4: the generations of heaven were created from heaven, those of earth from earth; origin 0 is Zion, 1 heaven, 2 earth. The Rabbis say both were created from Zion, citing Psalms 50:1–2, so heavenly and earthly things share origin 0. -/
namespace Talmud.HeavenAndEarthCreatedFromWhere
open Catalog

def paragraph4 : List String := ["וחכמים", "אומרים", "מציון", "נברא", "שנאמר", "(תהלים", "נ,", "א)", "מזמור", "לאסף", "אל", "אלהים", "ה'", "ואומר", "מציון", "מכלל", "יופי", "ממנו", "מוכלל", "יפיו", "של", "עולם"]
def paragraph5 : List String := ["תניא", "ר'", "אליעזר", "הגדול", "אומר", "(בראשית", "ב,", "ד)", "אלה", "תולדות", "השמים", "והארץ", "בהבראם", "ביום", "עשות", "ה'", "אלהים", "ארץ", "ושמים", "תולדות", "שמים", "משמים", "נבראו", "תולדות", "הארץ", "מארץ", "נבראו"]
def paragraph6 : List String := ["וחכמים", "אומרים", "אלו", "ואלו", "מציון", "נבראו", "שנאמר", "מזמור", "לאסף", "אל", "אלהים", "ה'", "דבר", "ויקרא", "ארץ", "ממזרח", "שמש", "עד", "מבואו", "ואומר", "מציון", "מכלל", "יופי", "אלהים", "הופיע", "ממנו", "מוכלל", "יופיו", "של", "עולם"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev origin (rabbis heavenly : Bool) : Nat := if rabbis then 0 else if heavenly then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 2 = ["אליעזר", "הגדול"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 41).take 4 = ["תולדות", "שמים", "משמים", "נבראו"]) ∧
    (origin false true = 1 ∧ origin false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 49).take 6 = ["וחכמים", "אומרים", "אלו", "ואלו", "מציון", "נבראו"]) ∧
    (origin true true = 0 ∧ origin true false = 0 ∧ origin true true ≠ origin false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeavenAndEarthCreatedFromWhere
