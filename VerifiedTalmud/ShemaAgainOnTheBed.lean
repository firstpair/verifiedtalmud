import VerifiedTalmud.Catalog
/-! 4b:27. The first flag marks recital in the synagogue, the second the bedtime. It is a mitzva to recite it again on his bed. “Say in your heart upon your bed and be still.” The Rabbi Yose who cites it is left unnamed because the passage does not settle which Rabbi Yose. -/
namespace Talmud.ShemaAgainOnTheBed
open Catalog

def words : List String := ["א\"ר", "יהושע", "בן", "לוי", "אע\"פ", "שקרא", "אדם", "ק\"ש", "בביהכ\"נ", "מצוה", "לקרותו", "על", "מטתו", "אמר", "רבי", "יוסי", "מאי", "קרא", "(תהלים", "ד,", "ה)", "רגזו", "ואל", "תחטאו", "אמרו", "בלבבכם", "על", "משכבכם", "ודומו", "סלה"]

abbrev mustRecite (inSynagogue onBed : Bool) : Bool := onBed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 9).take 4 = ["מצוה", "לקרותו", "על", "מטתו"]) ∧
    (mustRecite r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 26).take 4 = ["על", "משכבכם", "ודומו", "סלה"]) ∧
    (mustRecite true true = true ∧ mustRecite true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShemaAgainOnTheBed
