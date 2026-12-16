import VerifiedTalmud.Catalog
/-! 29b:5. The aligned narrative identifies Moses as speaker and Akiva as the teacher. The initial answer calls for silence and the request to see receives a direction to turn. The final protest receives the same answer as the opening question about transmission. The narrative supplies no explanatory rationale here. -/
namespace Talmud.MosesAsksAboutAkivasReward
open Catalog

def words : List String := ["חזר", "ובא", "לפני", "הקב\"ה", "אמר", "לפניו", "רבונו", "של", "עולם", "יש", "לך", "אדם", "כזה", "ואתה", "נותן", "תורה", "ע\"י", "אמר", "לו", "שתוק", "כך", "עלה", "במחשבה", "לפני", "אמר", "לפניו", "רבונו", "של", "עולם", "הראיתני", "תורתו", "הראני", "שכרו", "אמר", "לו", "חזור", "[לאחורך]", "חזר", "לאחוריו", "ראה", "ששוקלין", "בשרו", "במקולין", "אמר", "לפניו", "רבש\"ע", "זו", "תורה", "וזו", "שכרה", "א\"ל", "שתוק", "כך", "עלה", "במחשבה", "לפני"]

abbrev replies439 := [("transmission","silence"),("request","turn"),("reward","silence")]

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 13).take 4 = ["ואתה", "נותן", "תורה", "ע\"י"]) else
  if p = «rabbi-akiva» then decide ((words.drop 29).take 2 = ["הראיתני", "תורתו"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 8 = ["יש", "לך", "אדם", "כזה", "ואתה", "נותן", "תורה", "ע\"י"] ∧
     (words.drop 17).take 7 = ["אמר", "לו", "שתוק", "כך", "עלה", "במחשבה", "לפני"] ∧
     (words.drop 29).take 8 = ["הראיתני", "תורתו", "הראני", "שכרו", "אמר", "לו", "חזור", "[לאחורך]"]) ∧
    (replies439.take 2 = [("transmission","silence"),("request","turn")]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 46).take 10 = ["זו", "תורה", "וזו", "שכרה", "א\"ל", "שתוק", "כך", "עלה", "במחשבה", "לפני"]) ∧
    (replies439[2]? = some ("reward","silence") ∧ (replies439.map Prod.snd).head? = (replies439.map Prod.snd).getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesAsksAboutAkivasReward
