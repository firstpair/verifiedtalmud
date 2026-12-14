import VerifiedTalmud.Catalog
/-! 90a:10. The first flag marks a call to idolatry. The second records a sign such as the sun standing still. The same wording appears in the teaching of Rabbi Yose the Galilean. -/
namespace Talmud.ProphetIdolatryException
open Catalog

def words : List String := ["א\"ר", "אבהו", "א\"ר", "יוחנן", "בכל", "אם", "יאמר", "לך", "נביא", "עבור", "על", "דברי", "תורה", "שמע", "לו", "חוץ", "מעבודת", "כוכבים", "שאפילו", "מעמיד", "לך", "חמה", "באמצע", "הרקיע", "אל", "תשמע", "לו", "תניא", "רבי", "יוסי", "הגלילי", "אומר", "הגיע", "תורה", "לסוף", "דעתה", "של", "עבודת", "כוכבים", "לפיכך", "נתנה", "תורה", "ממשלה", "בה", "שאפילו", "מעמיד", "לך", "חמה", "באמצע", "הרקיע", "אל", "תשמע", "לו"]

abbrev obey (idolatry _sign : Bool) := !idolatry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 29).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (i s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 13).take 5 = ["שמע", "לו", "חוץ", "מעבודת", "כוכבים"]) ∧
    (obey i s = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 18).take 9 = ["שאפילו", "מעמיד", "לך", "חמה", "באמצע", "הרקיע", "אל", "תשמע", "לו"]) ∧
    (obey true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ProphetIdolatryException
