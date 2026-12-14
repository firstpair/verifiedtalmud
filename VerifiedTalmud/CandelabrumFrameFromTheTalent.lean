import VerifiedTalmud.Catalog
/-! 88b:19–20. The first flag marks the frame, the second a utensil (tongs, pans or lamps). Only the frame came from the talent. The first flag marks an explicit verse requiring gold, the second a part that blackens in use. Because the lamps’ mouths blacken, one might have thought the Torah, sparing Israel’s money, did not require gold; the verse requires it. -/
namespace Talmud.CandelabrumFrameFromTheTalent
open Catalog

def paragraph19 : List String := ["ר'", "יהושע", "בן", "קרחה", "אומר", "מנורה", "באה", "מן", "הככר", "ואין", "מלקחיה", "ומחתותיה", "ונרותיה", "באה", "מן", "הככר", "ואלא", "מה", "אני", "מקיים", "את", "כל", "הכלים", "האלה", "שהיו", "כלים", "של", "זהב"]
def paragraph20 : List String := ["זהב", "בהדיא", "כתיב", "בו", "(שמות", "כה,", "לז)", "ועשית", "את", "נרותיה", "שבעה", "והעלה", "את", "נרותיה", "והאיר", "אל", "עבר", "פניה", "ומלקחיה", "ומחתותיה", "זהב", "טהור", "לא", "נצרכא", "אלא", "לפי", "נרות", "סלקא", "דעתך", "אמינא", "הואיל", "ופי", "נרות", "אשחורי", "משחר", "התורה", "חסה", "על", "ממונן", "של", "ישראל"]

def words : List String := paragraph19 ++ paragraph20
abbrev fromTalent (frame utensil : Bool) := frame && !utensil
abbrev mustBeGold (explicitVerse blackens : Bool) := explicitVerse || !blackens

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 0).take 5 = ["ר'", "יהושע", "בן", "קרחה", "אומר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 5).take 6 = ["מנורה", "באה", "מן", "הככר", "ואין", "מלקחיה"]) ∧
    (fromTalent true false = true ∧ fromTalent f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 63).take 6 = ["התורה", "חסה", "על", "ממונן", "של", "ישראל"]) ∧
    (mustBeGold true b = true ∧ mustBeGold false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CandelabrumFrameFromTheTalent
