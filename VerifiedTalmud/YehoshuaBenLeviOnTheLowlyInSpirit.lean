import VerifiedTalmud.Catalog
/-! 5b:2–3. One who brings an offering is credited with that offering; one whose mind is lowly is credited as though he brought all the offerings. brought and all count offerings. Rabbi Yehoshua ben Levi says whoever appraises his ways in this world merits it. The first flag is that he appraises his ways; the second that he does so in this world. -/
namespace Talmud.YehoshuaBenLeviOnTheLowlyInSpirit
open Catalog

def paragraph2 : List String := ["א\"ר", "יהושע", "בן", "לוי", "בא", "וראה", "כמה", "גדולים", "נמוכי", "הרוח", "לפני", "הקב\"ה", "שבשעה", "שבית", "המקדש", "קיים", "אדם", "מקריב", "עולה", "שכר", "עולה", "בידו", "מנחה", "שכר", "מנחה", "בידו", "אבל", "מי", "שדעתו", "שפלה", "מעלה", "עליו", "הכתוב", "כאילו", "הקריב", "כל", "הקרבנות", "כולם", "שנאמר", "(תהלים", "נא,", "יט)", "זבחי", "אלהים", "רוח", "נשברה", "ולא", "עוד", "אלא", "שאין", "תפלתו", "נמאסת", "שנאמר", "(תהלים", "נא,", "יט)", "לב", "נשבר", "ונדכה", "אלהים", "לא", "תבזה"]
def paragraph3 : List String := ["ואמר", "ריב\"ל", "כל", "השם", "אורחותיו", "בעולם", "הזה", "זוכה", "ורואה", "בישועתו", "של", "הקב\"ה", "שנאמר", "(תהלים", "נ,", "כג)", "ושם", "דרך", "אראנו", "בישע", "אלהים", "אל", "תקרי", "ושם", "אלא", "ושם", "דרך"]

def words : List String := paragraph2 ++ paragraph3
abbrev creditedOfferings (lowlyInSpirit : Bool) (brought : Nat) (all : Nat) : Nat := if lowlyInSpirit then all else brought
abbrev seesSalvation (appraisesWays thisWorld : Bool) : Bool := appraisesWays && thisWorld

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (b a : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 26).take 10 = ["אבל", "מי", "שדעתו", "שפלה", "מעלה", "עליו", "הכתוב", "כאילו", "הקריב", "כל"]) ∧
    (creditedOfferings true b a = a ∧ creditedOfferings false b a = b) := by
  refine ⟨by decide, ?_⟩
  simp [creditedOfferings]

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 64).take 8 = ["כל", "השם", "אורחותיו", "בעולם", "הזה", "זוכה", "ורואה", "בישועתו"]) ∧
    (seesSalvation true true = true ∧ seesSalvation false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.YehoshuaBenLeviOnTheLowlyInSpirit
