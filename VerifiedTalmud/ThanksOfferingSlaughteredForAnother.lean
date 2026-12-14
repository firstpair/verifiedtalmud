import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7a:5–7. The flags mark slaughter for the sake of a thanks offering and Rav Ḥisda’s demand that it be for the owner’s own offering. Rabba calls it fit; Rav Ḥisda unfit. The flags mark a thanks offering and slaughter for the sake of a thanks offering. Abba Ḥanin, citing Rabbi Eliezer: a thanks offering is called a peace offering, but a peace offering is not called a thanks offering. -/
namespace Talmud.ThanksOfferingSlaughteredForAnother
open Catalog

def paragraph5 : List String := ["איתמר", "תודה", "ששחטה", "לשם", "תודת", "חבירו", "(כשרה)", "רבה", "אמר", "כשרה", "רב", "חסדא", "אמר", "פסולה"]
def paragraph6 : List String := ["רבה", "אמר", "כשרה", "תודה", "לשם", "תודה", "נשחטה", "רב", "חסדא", "אמר", "פסולה", "לשום", "שלמים", "דידיה", "נשחטה", "בעינן"]
def paragraph7 : List String := ["אמר", "רבה", "מנא", "אמינא", "לה", "דתניא", "(ויקרא", "ז,", "טו)", "ובשר", "זבח", "תודת", "שלמיו", "ביום", "הקריבו", "את", "זבחו", "וגו'", "אבא", "חנין", "אמר", "משום", "ר'", "אליעזר", "בא", "ללמד", "תודה", "ששחטה", "לשם", "שלמים", "כשרה", "שלמים", "שנשחטו", "לשם", "תודה", "פסולים", "ומה", "הפרש", "בין", "זה", "לזה", "תודה", "קרויה", "שלמים", "ואין", "שלמים", "קרויין", "תודה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev fitForAnother (forThanks ownRequired : Bool) := forThanks && !ownRequired
abbrev fitCross (isThanks forThanks : Bool) := isThanks || !forThanks

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 7).take 2 = ["רבה", "אמר"]) else
  if p = «rav-chisda» then decide ((words.drop 10).take 3 = ["רב", "חסדא", "אמר"]) else
  if p = «abba-hanan» then decide ((words.drop 48).take 2 = ["אבא", "חנין"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 53).take 2 = ["אליעזר", "בא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «abba-hanan» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 5 = ["תודה", "ששחטה", "לשם", "תודת", "חבירו"]) ∧
    (fitForAnother true false = true ∧ fitForAnother t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «abba-hanan» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 71).take 7 = ["תודה", "קרויה", "שלמים", "ואין", "שלמים", "קרויין", "תודה"]) ∧
    (fitCross true f = true ∧ fitCross false true = false ∧ fitCross false false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ThanksOfferingSlaughteredForAnother
