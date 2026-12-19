import VerifiedTalmud.Catalog
/-! 7a:8–11. For one thanksgiving offering designated for another, Rabba accepts the shared type. Rav Ḥisda requires the same owner. Reading the baraita as concerning one owner fits both positions. In Abba Ḥanin’s report from Rabbi Eliezer the inclusion runs one way. Even for a single owner, reversing actual and intended types changes credit exactly for distinct types. -/
namespace Talmud.ThanksgivingWithinThePeaceOfferings
open Catalog

def paragraph8 : List String := ["שלמים", "לשם", "תודה", "פסולה", "הא", "תודה", "לשם", "תודה", "כשרה", "מאי", "לאו", "דחבריה"]
def paragraph9 : List String := ["לא", "דידיה"]
def paragraph10 : List String := ["אבל", "דחבריה", "מאי", "פסולה", "אדתני", "שלמים", "לשם", "תודה", "פסולה", "ליתני", "תודה", "לשם", "תודה", "וכ\"ש", "שלמים", "לשם", "תודה"]
def paragraph11 : List String := ["שלמים", "לשם", "תודה", "דידיה", "איצטריך", "ליה", "סלקא", "דעתך", "אמינא", "מדתודה", "קרויה", "שלמים", "שלמים", "נמי", "קרויין", "תודה", "וכי", "שחיט", "להו", "לשם", "תודה", "ליכשרו", "קא", "משמע", "לן:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context7ap5 : List String := ["איתמר", "תודה", "ששחטה", "לשם", "תודת", "חבירו", "(כשרה)", "רבה", "אמר", "כשרה", "רב", "חסדא", "אמר", "פסולה"]
def context7ap7 : List String := ["אמר", "רבה", "מנא", "אמינא", "לה", "דתניא", "(ויקרא", "ז,", "טו)", "ובשר", "זבח", "תודת", "שלמיו", "ביום", "הקריבו", "את", "זבחו", "וגו'", "אבא", "חנין", "אמר", "משום", "ר'", "אליעזר", "בא", "ללמד", "תודה", "ששחטה", "לשם", "שלמים", "כשרה", "שלמים", "שנשחטו", "לשם", "תודה", "פסולים", "ומה", "הפרש", "בין", "זה", "לזה", "תודה", "קרויה", "שלמים", "ואין", "שלמים", "קרויין", "תודה"]
def labelFits (thanks intendedThanks : Bool) := thanks || !intendedThanks
def credited (strict sameOwner thanks intendedThanks : Bool) :=
  labelFits thanks intendedThanks && (!strict || sameOwner)
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context7ap5.drop 7).take 3 = ["רבה", "אמר", "כשרה"]) else
  if p = «rav-chisda» then decide ((context7ap5.drop 10).take 4 = ["רב", "חסדא", "אמר", "פסולה"]) else
  if p = «abba-hanan» then decide ((context7ap7.drop 18).take 2 = ["אבא", "חנין"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context7ap7.drop 22).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (own : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 0).take 12 = ["שלמים", "לשם", "תודה", "פסולה", "הא", "תודה", "לשם", "תודה", "כשרה", "מאי", "לאו", "דחבריה"] ∧
     (words.drop 12).take 2 = ["לא", "דידיה"]) ∧
    (credited false own true true ≠ credited true own true true ↔ own = false) := by
  refine ⟨by decide, ?_⟩
  cases own <;> decide

theorem consequence (strict a b : Bool) :
    (inPassage «abba-hanan» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 23).take 4 = ["ליתני", "תודה", "לשם", "תודה"] ∧
     (words.drop 31).take 6 = ["שלמים", "לשם", "תודה", "דידיה", "איצטריך", "ליה"] ∧
     (words.drop 40).take 7 = ["מדתודה", "קרויה", "שלמים", "שלמים", "נמי", "קרויין", "תודה"] ∧
     (words.drop 53).take 3 = ["קא", "משמע", "לן:"]) ∧
    (((context7ap7.drop 41).take 7 = ["תודה", "קרויה", "שלמים", "ואין", "שלמים", "קרויין", "תודה"]) ∧ (credited strict true a b ≠ credited strict true b a ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases strict <;> cases a <;> cases b <;> decide

end Talmud.ThanksgivingWithinThePeaceOfferings
