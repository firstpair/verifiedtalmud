import VerifiedTalmud.Catalog
/-! 26a:4–5. The first flag marks the Holy of Holies, the second that it is being renovated. Rava cites the baraita: artisans were lowered through openings in the loft in boxes so that their eyes would not feast on the Holy of Holies. Rabbi Shimon ben Pazi, quoting Rabbi Yehoshua ben Levi in the name of Bar Kappara, says sound, sight and smell are not subject to misuse; the boxes were an added stringency for the Holy of Holies, so Rava’s proof falls. -/
namespace Talmud.ArtisansLoweredInBoxes
open Catalog

def paragraph4 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "(דתניא)", "לולין", "היו", "פתוחין", "בעליית", "בית", "קדשי", "הקדשים", "שבהן", "משלשלין", "את", "האומנים", "בתיבות", "כדי", "שלא", "יזונו", "עיניהם", "מבית", "קדשי", "הקדשים", "והא", "הכא", "דלא", "אפשר", "וקא", "מיכוין", "ואסור"]
def paragraph5 : List String := ["ותסברא", "והאמר", "ר'", "שמעון", "בן", "פזי", "א\"ר", "יהושע", "בן", "לוי", "משום", "בר", "קפרא", "קול", "ומראה", "וריח", "אין", "בהן", "משום", "מעילה", "אלא", "מעלה", "עשו", "בבית", "קדשי", "הקדשים"]

def words : List String := paragraph4 ++ paragraph5
abbrev loweredInBoxes (holyOfHolies renovating : Bool) := holyOfHolies && renovating
abbrev noMisuse : List String := ["sound", "sight", "smell"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 34).take 4 = ["ר'", "שמעון", "בן", "פזי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 39).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «bar-kappara» then decide ((words.drop 43).take 2 = ["בר", "קפרא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 13).take 9 = ["שבהן", "משלשלין", "את", "האומנים", "בתיבות", "כדי", "שלא", "יזונו", "עיניהם"]) ∧
    (loweredInBoxes true true = true ∧ loweredInBoxes false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 45).take 7 = ["קול", "ומראה", "וריח", "אין", "בהן", "משום", "מעילה"]) ∧
    (noMisuse.length = 3 ∧ "sight" ∈ noMisuse) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArtisansLoweredInBoxes
