import VerifiedTalmud.Catalog
/-! 12a:1–2. The flags mark the reading “song only over wine”, wine present, and food present. If song is said over wine, libations alone require it; if over eating and drinking, wine alone does not. Rabbi Yonatan is the Amora, teacher of Rabbi Shmuel bar Naḥmani. A fortunate matter comes on an auspicious day and a harmful one on an inauspicious day. Rabbi Yosei is the Tanna Rabbi Yosei ben Ḥalafta. -/
namespace Talmud.SongOverLibationsAlone
open Catalog

def paragraph1 : List String := ["איבעיא", "להו", "נסכים", "הבאים", "בפני", "עצמן", "טעונין", "שירה", "או", "אין", "טעונין", "שירה", "כיון", "דאמר", "[רבי]", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "מנין", "שאין", "אומרים", "שירה", "אלא", "על", "היין", "[וכו']", "אמרינן", "או", "דלמא", "על", "אכילה", "ושתיה", "אמרינן", "אשתייה", "לחודה", "לא", "אמרינן"]
def paragraph2 : List String := ["ת\"ש", "ר'", "יוסי", "אומר", "מגלגלין", "זכות", "ליום", "זכאי", "וכו'"]

def words : List String := paragraph1 ++ paragraph2
abbrev needsSong (wineOnlyRule hasWine hasFood : Bool) : Bool := hasWine && (wineOnlyRule || hasFood)
abbrev scheduled (fortunate auspicious : Bool) : Bool := fortunate == auspicious

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 15).take 1 = ["שמואל"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 19).take 1 = ["יונתן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 41).take 1 = ["יוסי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 20).take 7 = ["מנין", "שאין", "אומרים", "שירה", "אלא", "על", "היין"]) ∧
    (needsSong true true f = true ∧ needsSong false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 43).take 4 = ["מגלגלין", "זכות", "ליום", "זכאי"]) ∧
    (scheduled true true = true ∧ scheduled false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SongOverLibationsAlone
