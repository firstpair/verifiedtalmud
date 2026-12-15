import VerifiedTalmud.Catalog
/-! 37a:10–12. The flag says the dispute is read as stringent. Then the first tanna limits the new crop to the land, and Rabbi Eliezer extends it abroad, since “dwelling” means wherever you dwell. The mishna’s ר"א is Rabbi Eliezer, as the mishna itself reads. On the lenient reading the first tanna applies the new crop abroad, and Rabbi Eliezer limits it to the land, since “dwelling” means after conquest and settlement. -/
namespace Talmud.NewCropAbroadForRabbiEliezer
open Catalog

def paragraph10 : List String := ["ואתא", "ר\"א", "למימר", "אף", "חדש", "נוהג", "בין", "בארץ", "בין", "בח\"ל", "מ\"ט", "מושב", "בכל", "מקום", "שאתם", "יושבים"]
def paragraph11 : List String := ["או", "דלמא", "לקולא", "פליג", "וה\"ק", "ת\"ק", "חוץ", "מן", "הערלה", "והכלאים", "דהלכתא", "גמירי", "לה", "וכ\"ש", "חדש", "דמושב", "כ\"מ", "שאתם", "יושבים", "משמע"]
def paragraph12 : List String := ["ואתא", "ר\"א", "למימר", "חדש", "אינו", "נוהג", "אלא", "בארץ", "דמושב", "לאחר", "ירושה", "וישיבה", "משמע", "ומאי", "אף", "אקמייתא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev appliesAbroad (p : Person) (stringentReading : Bool) : Bool := if p = «rabbi-eliezer-b-hyrcanus» then stringentReading else !stringentReading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 10 = ["ואתא", "ר\"א", "למימר", "אף", "חדש", "נוהג", "בין", "בארץ", "בין", "בח\"ל"]) ∧
    (appliesAbroad «rabbi-eliezer-b-hyrcanus» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 36).take 8 = ["ואתא", "ר\"א", "למימר", "חדש", "אינו", "נוהג", "אלא", "בארץ"]) ∧
    (appliesAbroad «rabbi-eliezer-b-hyrcanus» false = false ∧ appliesAbroad «rabbi-eliezer-b-hyrcanus» true ≠ appliesAbroad «rabbi-eliezer-b-hyrcanus» false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NewCropAbroadForRabbiEliezer
