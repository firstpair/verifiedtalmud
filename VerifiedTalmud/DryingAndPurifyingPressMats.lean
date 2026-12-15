import VerifiedTalmud.Catalog
/-! 75a:5–8. m counts months unused. Rabbi Abbahu cites the baraita: such mats are left twelve months. The flags mark boiling and placing under a running spout. Rabbi Yose (ben Ḥalafta): boil them; Rabban Shimon ben Gamliel, the second of the name and Rabbi Yose’s contemporary, cites him for the spout. Either purifies at once. -/
namespace Talmud.DryingAndPurifyingPressMats
open Catalog

def paragraph5 : List String := ["בעו", "מיניה", "מרבי", "אבהו", "הני", "גורגי", "דארמאי", "מאי"]
def paragraph6 : List String := ["א\"ל", "רבי", "אבהו", "תניתוה", "הרי", "שהיו", "גתיו", "ובית", "בדיו", "טמאין", "ובקש", "לעשותן", "בטהרה", "הדפין", "והעדשין", "והלולבין", "מדיחן", "והעקלין", "של", "נצרין", "ושל", "בצבוץ", "מנגבן", "ושל", "שיפה", "ושל", "גמי", "מישנן", "י\"ב", "חדש", "רשב\"ג", "אומר", "מניחן", "מגת", "לגת", "ומבד", "לבד"]
def paragraph7 : List String := ["היינו", "תנא", "קמא", "איכא", "בינייהו", "חורפי", "ואפלי"]
def paragraph8 : List String := ["ר'", "יוסי", "אומר", "הרוצה", "לטהרן", "מיד", "מגעילן", "ברותחין", "או", "חולטן", "במי", "זיתים", "רשב\"ג", "משום", "ר'", "יוסי", "אומר", "מניחן", "תחת", "צינור", "שמימיו", "מקלחין", "או", "במעין", "שמימיו", "רודפין", "וכמה", "עונה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev monthsShort (m : Nat) : Nat := 12 - m
abbrev purifiedNow (boiled underSpout : Bool) : Bool := boiled || underSpout

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 3).take 1 = ["אבהו"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 38).take 1 = ["רשב\"ג"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 52).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 31).take 7 = ["ושל", "שיפה", "ושל", "גמי", "מישנן", "י\"ב", "חדש"]) ∧
    (m ≥ 12 → monthsShort m = 0) := by
  refine ⟨by decide, ?_⟩
  unfold monthsShort
  omega

theorem consequence (b s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 55).take 5 = ["הרוצה", "לטהרן", "מיד", "מגעילן", "ברותחין"]) ∧
    (purifiedNow b s = false ↔ b = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.DryingAndPurifyingPressMats
