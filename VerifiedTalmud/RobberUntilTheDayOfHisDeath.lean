import VerifiedTalmud.Catalog
/-! 39b:1–2. He was a robber [ḥamtzan] until the day of his death. The flags mark a ḥamtzan and the whole of his life. Rabba bar bar Sheila (left unnamed: the Hebrew is uncertain) cites Psalms 71:4; Rava cites Isaiah 1:17, “relieve the oppressed”. -/
namespace Talmud.RobberUntilTheDayOfHisDeath
open Catalog

def paragraph1 : List String := ["חמצן", "עד", "יום", "מותו"]
def paragraph2 : List String := ["אמר", "רבה", "בר", "(בר)", "שילא", "מאי", "קרא", "(תהלים", "עא,", "ד)", "אלהי", "פלטני", "מיד", "רשע", "מכף", "מעול", "וחומץ", "רבא", "אמר", "מהכא", "(ישעיהו", "א,", "יז)", "למדו", "היטב", "דרשו", "משפט", "אשרו", "חמוץ", "אשרו", "חמוץ", "ואל", "תאשרו", "חומץ"]

def words : List String := paragraph1 ++ paragraph2
abbrev source (p : Person) (isaiah : Bool) : String := if p = «rava» then (if isaiah then "Isaiah 1:17" else "none") else "Psalms 71:4"
abbrev robber (hamtzan untilDeath : Bool) : Bool := hamtzan && untilDeath

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 21).take 1 = ["רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["חמצן", "עד", "יום", "מותו"]) ∧
    (robber true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 21).take 12 = ["רבא", "אמר", "מהכא", "(ישעיהו", "א,", "יז)", "למדו", "היטב", "דרשו", "משפט", "אשרו", "חמוץ"]) ∧
    (source «rava» true = "Isaiah 1:17") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RobberUntilTheDayOfHisDeath
