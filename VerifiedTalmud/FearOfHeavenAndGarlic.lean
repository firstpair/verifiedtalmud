import VerifiedTalmud.Catalog
/-! 31b:3–4. Rabbi Yoḥanan reports it in the name of Rabbi Elazar, who is left unnamed because the patronymic is not given. Rav Ulla’s parable: one who sinned a little should not add to it. -/
namespace Talmud.FearOfHeavenAndGarlic
open Catalog

def paragraph3 : List String := ["תסתיים", "דרבי", "אלעזר", "הוא", "דאמר", "דגבר", "דחיל", "חטאין", "הוא", "דא\"ר", "יוחנן", "משום", "ר'", "אלעזר", "אין", "לו", "להקב\"ה", "בעולמו", "אלא", "יראת", "שמים", "בלבד", "שנאמר", "(דברים", "י,", "יב)", "ועתה", "ישראל", "מה", "ה'", "אלהיך", "שואל", "מעמך", "כי", "אם", "ליראה", "וגו'", "וכתיב", "(איוב", "כח,", "כח)", "ויאמר", "לאדם", "הן", "יראת", "ה'", "היא", "חכמה", "וגו'", "שכן", "בלשון", "יוני", "קורין", "לאחת", "הן", "תסתיים:"]
def paragraph4 : List String := ["דרש", "רב", "עולא", "מאי", "דכתיב", "(קהלת", "ז,", "יז)", "אל", "תרשע", "הרבה", "וגו'", "הרבה", "הוא", "דלא", "לירשע", "הא", "מעט", "לירשע", "אלא", "מי", "שאכל", "שום", "וריחו", "נודף", "יחזור", "ויאכל", "שום", "אחר", "ויהא", "ריחו", "נודף"]

def words : List String := paragraph3 ++ paragraph4
abbrev treasured (fearOfHeaven otherVirtue : Bool) := fearOfHeaven || (otherVirtue && false)
abbrev odour (eaten more : Nat) : Nat := eaten + more

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוחנן"]) else
  false

theorem textualCase (f o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 3 = ["יראת", "שמים", "בלבד"]) ∧
    (treasured f o = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 81).take 7 = ["יחזור", "ויאכל", "שום", "אחר", "ויהא", "ריחו", "נודף"]) ∧
    (odour 1 0 < odour 1 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FearOfHeavenAndGarlic
