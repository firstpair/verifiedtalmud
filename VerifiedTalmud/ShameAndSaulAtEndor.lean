import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12b:9–11. The first flag marks a transgression, the second that the sinner is ashamed of it. He had killed Nob, the city of priests, and was ashamed to ask through a priest; so his shame is the sign of his forgiveness. -/
namespace Talmud.ShameAndSaulAtEndor
open Catalog

def paragraph9 : List String := ["ואמר", "רבה", "בר", "חיננא", "סבא", "משמיה", "דרב", "כל", "העושה", "דבר", "עבירה", "ומתבייש", "בו", "מוחלין", "לו", "על", "כל", "עונותיו", "שנאמר", "(יחזקאל", "טז,", "סג)", "למען", "תזכרי", "ובשת", "ולא", "יהיה", "לך", "עוד", "פתחון", "פה", "מפני", "כלמתך", "בכפרי", "לך", "לכל", "אשר", "עשית", "נאם", "ה'", "אלהים"]
def paragraph10 : List String := ["דילמא", "צבור", "שאני", "אלא", "מהכא", "(שמואל", "א", "כח,", "טו)", "ויאמר", "שמואל", "אל", "שאול", "למה", "הרגזתני", "להעלות", "אותי", "ויאמר", "שאול", "צר", "לי", "מאד", "ופלשתים", "נלחמים", "בי", "וה'", "סר", "מעלי", "ולא", "ענני", "עוד", "גם", "ביד", "הנביאים", "גם", "בחלומות", "ואקראה", "לך", "להודיעני", "מה", "אעשה", "ואילו", "אורים", "ותומים", "לא", "קאמר"]
def paragraph11 : List String := ["משום", "דקטליה", "לנוב", "עיר", "הכהנים"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev forgiven (sinned ashamed : Bool) := !sinned || ashamed
abbrev mentionsUrim (killedNob ashamed : Bool) := !(killedNob && ashamed)

def inPassage (p : Person) : Bool :=
  if p = «rabba-b-hinena-sava» then decide ((words.drop 1).take 4 = ["רבה", "בר", "חיננא", "סבא"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["משמיה", "דרב"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 50).take 2 = ["ויאמר", "שמואל"]) else
  if p = «king-saul» then decide ((words.drop 52).take 2 = ["אל", "שאול"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabba-b-hinena-sava» = true ∧
     inPassage «rav» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 7).take 8 = ["כל", "העושה", "דבר", "עבירה", "ומתבייש", "בו", "מוחלין", "לו"]) ∧
    (forgiven true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabba-b-hinena-sava» = true ∧
     inPassage «rav» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 87).take 5 = ["משום", "דקטליה", "לנוב", "עיר", "הכהנים"]) ∧
    (mentionsUrim true true = false ∧ mentionsUrim false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShameAndSaulAtEndor
