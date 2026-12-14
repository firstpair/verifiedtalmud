import VerifiedTalmud.Catalog
/-! 149b:10–11. The flags record that the lot was cast over the nobles of the kingdom and that it fixed whose day it was. The wicked king is not named in the paragraph. The verse joins the rest of the earth with the outbreak of song. The inference is that there was none while that king lived. -/
namespace Talmud.LotsOverTheNobles
open Catalog

def paragraph10 : List String := ["מאי", "משמע", "דהאי", "חלשים", "לישנא", "דפורא", "הוא", "דכתיב", "(ישעיהו", "יד,", "יב)", "איך", "נפלת", "משמים", "הילל", "בן", "שחר", "נגדעת", "לארץ", "חולש", "על", "גוים", "וגו'", "אמר", "רבה", "בר", "רב", "הונא", "מלמד", "שהיה", "מטיל", "פור", "על", "גדולי", "מלכות", "לידע", "איזה", "בן", "יומו", "של", "משכב", "זכור", "וכתיב", "(ישעיהו", "יד,", "יח)", "כל", "מלכי", "גוים", "כולם", "וגו'", "אמר", "רבי", "יוחנן", "שנחו", "ממשכב", "זכור"]
def paragraph11 : List String := ["וא\"ר", "יוחנן", "כל", "ימיו", "של", "אותו", "רשע", "לא", "נמצא", "שחוק", "בפה", "כל", "בריה", "שנאמר", "(ישעיהו", "יד,", "ז)", "נחה", "שקטה", "כל", "הארץ", "פצחו", "רנה", "מכלל", "דעד", "השתא", "לא", "הוה", "רנה"]

def words : List String := paragraph10 ++ paragraph11
abbrev castLot (overNobles daily : Bool) := overNobles && daily
abbrev songBegan (tyrantAlive earthAtRest : Bool) := !tyrantAlive && earthAtRest

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 24).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 53).take 1 = ["יוחנן"]) else
  false

theorem textualCase (n d : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 7 = ["מלמד", "שהיה", "מטיל", "פור", "על", "גדולי", "מלכות"]) ∧
    (castLot n d = true ↔ n = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases d <;> decide

theorem consequence (a r : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 64).take 6 = ["לא", "נמצא", "שחוק", "בפה", "כל", "בריה"] ∧
     (words.drop 80).take 6 = ["מכלל", "דעד", "השתא", "לא", "הוה", "רנה"]) ∧
    (songBegan a r = true ↔ a = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.LotsOverTheNobles
