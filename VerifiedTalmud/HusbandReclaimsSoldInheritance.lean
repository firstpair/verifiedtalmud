import VerifiedTalmud.Catalog
/-! 78b:6–7. The flags select the later vote of “our Rabbis”, mark that she is married, and mark property that fell to her before betrothal. Rabbi Ḥanina ben Akavya is taken to be the tanna catalogued as Ḥananya ben Akavya. Rabbi Yehuda and Rabbi Ḥanina ben Akavya uphold her sale of property that fell to her before betrothal; the later vote lets the husband reclaim it as well. -/
namespace Talmud.HusbandReclaimsSoldInheritance
open Catalog

def paragraph6 : List String := ["רב", "ושמואל", "דאמרי", "תרוויהו", "בין", "שנפלו", "לה", "נכסים", "עד", "שלא", "נתארסה", "בין", "שנפלו", "לה", "נכסים", "משנתארסה", "וניסת", "הבעל", "מוציא", "מיד", "הלקוחות"]
def paragraph7 : List String := ["כמאן", "דלא", "כרבי", "יהודה", "ולא", "כר'", "חנינא", "בן", "עקביא", "אינהו", "דאמרי", "כרבותינו", "דתניא", "רבותינו", "חזרו", "ונמנו", "בין", "שנפלו", "לה", "עד", "שלא", "תתארס", "ובין", "שנפלו", "לה", "משנתארסה", "וניסת", "הבעל", "מוציא", "מיד", "הלקוחות:"]

def words : List String := paragraph6 ++ paragraph7
abbrev reclaims (laterVote married fellBeforeBetrothal : Bool) : Bool := married && (laterVote || !fellBeforeBetrothal)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["ושמואל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 1 = ["יהודה"]) else
  if p = «rabbi-hananyah-b-akabia» then decide ((words.drop 29).take 1 = ["עקביא"]) else
  false

theorem textualCase (m b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-hananyah-b-akabia» = true ∧
     (words.drop 16).take 5 = ["וניסת", "הבעל", "מוציא", "מיד", "הלקוחות"]) ∧
    (reclaims true m b = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-hananyah-b-akabia» = true ∧
     (words.drop 34).take 3 = ["רבותינו", "חזרו", "ונמנו"]) ∧
    (reclaims r true true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HusbandReclaimsSoldInheritance
