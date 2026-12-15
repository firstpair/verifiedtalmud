import VerifiedTalmud.Catalog
/-! 33a:23. Since the injured party is only a creditor owed money, the sale might stand. Rava asks Rav Naḥman. The first flag is the creditor view; the second that the injured party owns a share of the ox. Whether, by Rabbi Yishmael, the sale of the ox by the one liable holds. The first flag is the creditor view; the second that the injured party owns a share of the ox. -/
namespace Talmud.RavaAsksAboutTheSoldOx
open Catalog

def words : List String := ["בעא", "מיניה", "רבא", "מר\"נ", "מכרו", "מזיק", "לר'", "ישמעאל", "מהו", "כיון", "דא\"ר", "ישמעאל", "בעל", "חוב", "הוא", "וזוזי", "הוא", "דמסיק", "ליה", "מכור", "או", "דלמא"]

abbrev saleValid (creditorView ownsOx : Bool) : Bool := creditorView && !ownsOx

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 1 = ["מר\"נ"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 7).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 12).take 8 = ["בעל", "חוב", "הוא", "וזוזי", "הוא", "דמסיק", "ליה", "מכור"]) ∧
    (saleValid true false = true ∧ saleValid c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 5 = ["מכרו", "מזיק", "לר'", "ישמעאל", "מהו"]) ∧
    (saleValid false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RavaAsksAboutTheSoldOx
