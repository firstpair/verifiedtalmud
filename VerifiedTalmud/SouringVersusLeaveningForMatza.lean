import VerifiedTalmud.Catalog
/-! 70b:3. Classify the grain by its potential when wetted. Assume all other conditions for preparing unleavened matza. Read spoilage here as spoilage alone. The school of Eliezer ben Yaakov is left unnumbered. -/
namespace Talmud.SouringVersusLeaveningForMatza
open Catalog

def words : List String := ["והתם", "גופה", "מנלן", "אמר", "ריש", "לקיש", "וכן", "תנא", "דבי", "ר'", "ישמעאל", "וכן", "תנא", "דבי", "ר'", "אליעזר", "בן", "יעקב", "אמר", "קרא", "(דברים", "טז,", "ג)", "לא", "תאכל", "עליו", "חמץ", "שבעת", "ימים", "תאכל", "עליו", "מצות", "לחם", "עוני", "דברים", "הבאים", "לידי", "חימוץ", "אדם", "יוצא", "בהן", "ידי", "חובתו", "בפסח", "יצאו", "אלו", "שאין", "באין", "לידי", "חימוץ", "אלא", "לידי", "סירחון:"]

inductive Response where | leaven | spoil deriving DecidableEq
abbrev grainTest (r : Response) := r = .leaven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 9).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 34).take 10 = ["דברים", "הבאים", "לידי", "חימוץ", "אדם", "יוצא", "בהן", "ידי", "חובתו", "בפסח"]) ∧
    (grainTest .leaven) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Response) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 44).take 9 = ["יצאו", "אלו", "שאין", "באין", "לידי", "חימוץ", "אלא", "לידי", "סירחון:"]) ∧
    (¬ grainTest r ↔ r = .spoil) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SouringVersusLeaveningForMatza
