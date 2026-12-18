import VerifiedTalmud.Catalog
import VerifiedTalmud.ReckoningAmongTheNations
/-! 39a:16. The interlocutor explicitly includes Israel within the comparison class. Treat the content of the quoted predicate abstractly. Check the verse completed on Sanhedrin 39b, paragraph 1, and apply its compiled membership test. The exclusion pertains to this collective designation. -/
namespace Talmud.AvinaAndTheScopeOfAllNations
open Catalog

def words : List String := ["אמר", "ליה", "ההוא", "מינא", "לרבי", "אבינא", "כתיב", "(שמואל", "ב", "ז,", "כג)", "מי", "כעמך", "כישראל", "גוי", "אחד", "בארץ", "מאי", "רבותייהו", "אתון", "נמי", "ערביתו", "בהדן", "דכתיב", "(ישעיהו", "מ,", "יז)", "כל", "הגוים", "כאין", "נגדו", "אמר", "ליה", "מדידכו", "אסהידו", "עלן", "דכתיב"]

abbrev nextLine1235 := Talmud.ReckoningAmongTheNations.words.drop 3
abbrev all1235 {α : Type} (included applies : α → Prop) := ∀ x, included x → applies x

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avina» then decide ((words.drop 4).take 2 = ["לרבי", "אבינא"]) else
  false

theorem textualCase {α : Type} (i p : α → Prop) (israel : α) :
    (inPassage «rabbi-avina» = true ∧
     (words.drop 17).take 6 = ["מאי", "רבותייהו", "אתון", "נמי", "ערביתו", "בהדן"] ∧
     (words.drop 27).take 4 = ["כל", "הגוים", "כאין", "נגדו"]) ∧
    (all1235 i p → i israel → p israel) := by
  refine ⟨by decide, ?_⟩
  intro h hi
  exact h israel hi

theorem consequence (g : Bool) :
    (inPassage «rabbi-avina» = true ∧
     (words.drop 31).take 6 = ["אמר", "ליה", "מדידכו", "אסהידו", "עלן", "דכתיב"]) ∧
    (nextLine1235 = ["ובגוים","לא","יתחשב"] ∧ Talmud.ReckoningAmongTheNations.included459 true g = false ∧ Talmud.ReckoningAmongTheNations.included459 false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AvinaAndTheScopeOfAllNations
