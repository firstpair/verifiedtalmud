import VerifiedTalmud.Catalog
/-! 50a:16. Three words, “Bless the Lord”, then silence, as Rabbi Akiva rules; the congregation called out the four-word form. Rafram bar Pappa is linked to rafram-(i). Why take sides in a dispute, when the custom follows Rabbi Yishmael, who adds “the blessed One”: four words whichever side one holds. -/
namespace Talmud.BlessTheLordTheBlessedOne
open Catalog

def words : List String := ["ר'", "ישמעאל", "אומר:", "רפרם", "בר", "פפא", "איקלע", "לבי", "כנישתא", "דאבי", "גיבר", "קם", "קרא", "בספרא", "ואמר", "ברכו", "את", "ה'", "ואשתיק", "ולא", "אמר", "המבורך", "אוושו", "כ\"ע", "ברכו", "את", "ה'", "המבורך", "אמר", "רבא", "פתיא", "אוכמא", "בהדי", "פלוגתא", "למה", "לך", "ועוד", "הא", "נהוג", "עלמא", "כרבי", "ישמעאל:"]

abbrev wordsSaid (followsAkiva addsBlessed : Bool) : Nat := if followsAkiva && !addsBlessed then 3 else 4

def inPassage (p : Person) : Bool :=
  if p = «rafram-(i)» then decide ((words.drop 3).take 3 = ["רפרם", "בר", "פפא"]) else
  if p = «rava» then decide ((words.drop 28).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rafram-(i)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 8 = ["ואמר", "ברכו", "את", "ה'", "ואשתיק", "ולא", "אמר", "המבורך"]) ∧
    (wordsSaid true false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rafram-(i)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 36).take 4 = ["ועוד", "הא", "נהוג", "עלמא"]) ∧
    (wordsSaid a true = 4 ∧ wordsSaid false a = 4) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BlessTheLordTheBlessedOne
