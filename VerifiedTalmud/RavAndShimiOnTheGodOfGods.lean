import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 110a:5. The flags mark offerings in every place and their being to My name. Malachi seems to say both, so God’s name is known everywhere. The flags mark calling Him the God of gods and serving idols. The nations call Him God of gods but still serve idols, so they do not worship Him. -/
namespace Talmud.RavAndShimiOnTheGodOfGods
open Catalog

def words : List String := ["איתיביה", "רב", "שימי", "בר", "חייא", "לרב", "(מלאכי", "א,", "יא)", "ממזרח", "שמש", "ועד", "מבואו", "גדול", "שמי", "בגוים", "ובכל", "מקום", "מוקטר", "מוגש", "לשמי", "ומנחה", "טהורה", "אמר", "ליה", "שימי", "את", "דקרו", "ליה", "אלהא", "דאלהא"]

abbrev offeringsToMyName (everyPlace toMyName : Bool) := everyPlace && toMyName
abbrev worshipsGod (callsHimGodOfGods servesIdols : Bool) := callsHimGodOfGods && !servesIdols

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-hiyya» then decide ((words.drop 1).take 4 = ["רב", "שימי", "בר", "חייא"]) else
  if p = «rav» then decide ((words.drop 5).take 1 = ["לרב"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 5 = ["ובכל", "מקום", "מוקטר", "מוגש", "לשמי"]) ∧
    (offeringsToMyName true true = true ∧ offeringsToMyName e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 26).take 5 = ["את", "דקרו", "ליה", "אלהא", "דאלהא"]) ∧
    (worshipsGod true true = false ∧ worshipsGod true false = true ∧ worshipsGod false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavAndShimiOnTheGodOfGods
