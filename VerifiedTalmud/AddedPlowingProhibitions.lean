import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22a:5–7. The mishna counts eight; each objection adds one prohibition the plowman could also violate. Rav Hoshaya adds sowing in the stream valley of the broken-necked heifer. Rav Ḥananya adds erasing the divine name, Rabbi Abbahu cutting off a leprous mark. -/
namespace Talmud.AddedPlowingProhibitions
open Catalog

def paragraph5 : List String := ["מתקיף", "לה", "רב", "הושעיא", "וליחשוב", "נמי", "הזורע", "בנחל", "איתן", "ואזהרתיה", "מהכא", "(דברים", "כא,", "ד)", "אשר", "לא", "יעבד", "בו", "ולא", "יזרע"]
def paragraph6 : List String := ["מתקיף", "לה", "רב", "חנניא", "וליחשוב", "נמי", "המוחק", "את", "השם", "בהליכתו", "ואזהרתיה", "מהכא", "(דברים", "יב,", "ג)", "ואבדתם", "את", "שמם", "וגו'", "(ו)", "לא", "תעשון", "כן", "לה'", "אלהיכם"]
def paragraph7 : List String := ["מתקיף", "לה", "ר'", "אבהו", "וליחשוב", "נמי", "הקוצץ", "את", "בהרתו", "ואזהרתיה", "מהכא", "(דברים", "כד,", "ח)", "השמר", "בנגע", "הצרעת"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev listed (base added : Nat) : Nat := base + added

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 2).take 2 = ["רב", "הושעיא"]) else
  if p = «rav-hananya» then decide ((words.drop 22).take 2 = ["רב", "חנניא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 48).take 1 = ["אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rav-hananya» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 4).take 5 = ["וליחשוב", "נמי", "הזורע", "בנחל", "איתן"]) ∧
    (listed 8 1 = 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rav-hananya» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 51).take 3 = ["הקוצץ", "את", "בהרתו"]) ∧
    (listed 8 3 = 11) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AddedPlowingProhibitions
