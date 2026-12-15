import VerifiedTalmud.Catalog
/-! 30b:11–12. “The path” is acts of kindness, and “they shall walk” (visiting the sick) is also a kindness; the Gemara asks why both are listed: two. First flag: the visitor is the sick man’s contemporary; second: his visit takes one sixtieth of the illness. Even so he must go. -/
namespace Talmud.VisitingTheSickAsAContemporary
open Catalog

def paragraph11 : List String := ["דתני", "רב", "יוסף", "(שמות", "יח,", "כ)", "והודעת", "להם", "זה", "בית", "חייהם", "את", "הדרך", "זו", "גמילות", "חסדים", "[(אשר)", "ילכו", "זה", "ביקור", "חולים", "בה", "זו", "קבורה", "ואת", "המעשה", "זה", "הדין", "אשר", "יעשון", "זו", "לפנים", "משורת", "הדין:"]
def paragraph12 : List String := ["אמר", "מר", "(אשר)", "ילכו", "זה", "ביקור", "חולים", "היינו", "גמילות", "חסדים", "לא", "נצרכה", "אלא", "לבן", "גילו", "דאמר", "מר", "בן", "גילו", "נוטל", "אחד", "מששים", "בחליו", "ואפי'", "הכי", "מבעי", "ליה", "למיזל", "לגביה"]

def words : List String := paragraph11 ++ paragraph12
abbrev kindnessActs : Nat := 2
abbrev mustVisit (contemporary takesSixtieth : Bool) : Bool := contemporary || takesSixtieth

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 5 = ["את", "הדרך", "זו", "גמילות", "חסדים"]) ∧
    (kindnessActs = 2 ∧ (k < kindnessActs → k ≤ 1)) := by
  refine ⟨by decide, ?_⟩
  unfold kindnessActs
  omega

theorem consequence (c s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 51).take 6 = ["בן", "גילו", "נוטל", "אחד", "מששים", "בחליו"]) ∧
    (mustVisit true s = true ∧ mustVisit c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.VisitingTheSickAsAContemporary
