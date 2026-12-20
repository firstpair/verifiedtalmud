import VerifiedTalmud.Catalog
import VerifiedTalmud.AHouseAndAnInstruction
/-! 21a:1, 21a:2–3, 21a:6–7, 21a:13, 21a:14, 21a:16. Rav Sheshet distinguishes a portion in the owner’s name from an extra portion in the agent’s name. Using the additive allocation, an extra order leaves the first share assigned in full. Compare an express choice of either source with naming only one. Use owner, agent and later shopkeeper as the three coordinates. With a non-agent messenger a deviation moves liability to the shopkeeper on later use. Naming either source makes both choices effective. In the separate case of a messenger without formal agency, Rabbi Elazar’s vat analogy motivates attributing a correctly executed instruction to the owner. Use half-peruta units. A complying half and a deviating half exhaust the coin, yet neither reaches the individual threshold. They are the unique nonnegative split with that result. Both halves now count as deviations. Under a fixed single peruta, liability of the agent requires that no part be correctly spent. For the three-sela robe and three-sela cloak assume each payment reaches the threshold. The first opinion credits the robe to the owner. Rabbi Yehuda denies a compliant purchase where the owner required a larger robe. Keep the agent’s deviation fixed. -/
namespace Talmud.SpokenInstructionsAndSplitPurchases
open Catalog

def paragraph1 : List String := ["מהו", "דתימא", "עקר", "שליח", "שליחותיה", "דבעה\"ב", "ולא", "למעול", "קמ\"ל"]
def paragraph2 : List String := ["מתני׳", "אמר", "לו", "הבא", "לי", "מן", "החלון", "או", "מן", "הדלוסקמא", "והביא", "לו", "אע\"פ", "שאמר", "בעה\"ב", "לא", "היה", "בלבי", "אלא", "מזה", "והביא", "מזה", "בעה\"ב", "מעל", "אבל", "אם", "אמר", "לו", "הבא", "לי", "מן", "החלון", "והביא", "לו", "מן", "הדלוסקמא", "או", "מן", "הדלוסקמא", "והביא", "לו", "מן", "החלון", "השליח", "מעל"]
def paragraph3 : List String := ["שלח", "ביד", "חרש", "שוטה", "וקטן", "אם", "עשו", "שליחותו", "בעה\"ב", "מעל", "לא", "עשו", "שליחותו", "חנווני", "מעל"]
def paragraph6 : List String := ["גמ׳", "מאי", "קמ\"ל", "דברים", "שבלב", "אינם", "דברים"]
def paragraph7 : List String := ["שילח", "ביד", "חרש", "שוטה", "וקטן", "אם", "עשו", "[וכו']", "והא", "לאו", "בני", "שליחותא", "נינהו"]
def paragraph13 : List String := ["מתני׳", "נתן", "לו", "פרוטה", "אמר", "לו", "הבא", "לי", "בחציה", "נרות", "ובחציה", "פתילות", "והלך", "והביא", "לו", "בכולה", "פתילות", "או", "בכולה", "נרות", "או", "שאמר", "לו", "הבא", "לי", "בכולה", "נרות", "או", "בכולה", "פתילות", "והלך", "והביא", "בחציה", "נרות", "ובחציה", "פתילות", "שניהם", "לא", "מעלו"]
def paragraph14 : List String := ["אבל", "אם", "אמר", "לו", "הבא", "לי", "בחציה", "נרות", "ממקום", "פלוני", "ובחציה", "פתילות", "ממקום", "פלוני", "והלך", "והביא", "לו", "נרות", "ממקום", "פתילות", "ופתילות", "ממקום", "נרות", "השליח", "מעל"]
def paragraph16 : List String := ["נתן", "לו", "דינר", "זהב", "ואמר", "לו", "לך", "והבא", "לי", "חלוק"]
def context20bp11 : List String := ["אמר", "רב", "ששת", "דאמר", "שליח", "טול", "אחת", "מדעתו", "ואחת", "מדעתי"]
def context21ap8 : List String := ["א\"ר", "אלעזר", "עשאום", "כמעטן", "של", "זיתים"]
def context21ap9 : List String := ["דתנן", "הזיתים", "מאימתי", "מקבלין", "טומאה", "משיזיעו", "זיעת", "המעטן", "ולא", "זיעת", "הקופה"]
def context21bp1 : List String := ["והלך", "והביא", "לו", "בשלשה", "חלוק", "ובשלשה", "טלית", "שניהם", "מעלו", "ר'", "יהודה", "אומר", "בעה\"ב", "לא", "מעל", "שהוא", "אומר", "לו", "חלוק", "גדול", "הייתי", "מבקש", "והבאת", "לי", "קטן", "ורע"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph6 ++ paragraph7 ++ paragraph13 ++ paragraph14 ++ paragraph16

open AHouseAndAnInstruction
def recipientLiable (competent followed : Bool) :=
  (followed, competent && !followed, !competent && !followed)
def directions (both stated used : Bool) := both || (stated == used)
def liabilities (authorized changed : Nat) :=
  (decide (2 ≤ authorized), decide (2 ≤ changed))

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context20bp11.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context21ap8.drop 0).take 6 = ["א\"ר", "אלעזר", "עשאום", "כמעטן", "של", "זיתים"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context21bp1.drop 10).take 2 = ["יהודה", "אומר"]) else
  false

theorem firstPortion (n x : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (context20bp11.drop 5).take 5 = ["טול", "אחת", "מדעתו", "ואחת", "מדעתי"] ∧
     (words.drop 2).take 7 = ["עקר", "שליח", "שליחותיה", "דבעה\"ב", "ולא", "למעול", "קמ\"ל"]) ∧
    (portions n (n+x) (n+x) = (n,x,0)) := by
  refine ⟨by decide, ?_⟩
  simp [portions] <;> omega

theorem authorizedSource (b x y : Bool) :
    ((words.drop 12).take 7 = ["הבא", "לי", "מן", "החלון", "או", "מן", "הדלוסקמא"] ∧
     (words.drop 59).take 10 = ["אם", "עשו", "שליחותו", "בעה\"ב", "מעל", "לא", "עשו", "שליחותו", "חנווני", "מעל"]) ∧
    (recipientLiable false (directions b x y) = (false,false,true) ↔ b = false ∧ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases x <;> cases y <;> decide

theorem unspoken (c x y : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (context21ap9.drop 6).take 5 = ["זיעת", "המעטן", "ולא", "זיעת", "הקופה"] ∧
     (words.drop 72).take 4 = ["דברים", "שבלב", "אינם", "דברים"] ∧
     (words.drop 84).take 5 = ["והא", "לאו", "בני", "שליחותא", "נינהו"]) ∧
    (recipientLiable c (directions true x y) = (true,false,false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases x <;> cases y <;> decide

theorem oneHalfEach (a b : Nat) :
    ((words.drop 95).take 6 = ["הבא", "לי", "בחציה", "נרות", "ובחציה", "פתילות"] ∧
     (words.drop 125).take 3 = ["שניהם", "לא", "מעלו"]) ∧
    (a+b = 2 → (liabilities a b = (false,false) ↔ a = 1 ∧ b = 1)) := by
  refine ⟨by decide, ?_⟩
  simp [liabilities] <;> omega

theorem exchangedPlaces (a b : Nat) :
    ((words.drop 145).take 8 = ["נרות", "ממקום", "פתילות", "ופתילות", "ממקום", "נרות", "השליח", "מעל"]) ∧
    (a+b = 2 → (liabilities a b = (false,true) ↔ a = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [liabilities] <;> omega

theorem robe (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context21bp1.drop 0).take 9 = ["והלך", "והביא", "לו", "בשלשה", "חלוק", "ובשלשה", "טלית", "שניהם", "מעלו"] ∧
     (context21bp1.drop 18).take 4 = ["חלוק", "גדול", "הייתי", "מבקש"] ∧
     (words.drop 153).take 10 = ["נתן", "לו", "דינר", "זהב", "ואמר", "לו", "לך", "והבא", "לי", "חלוק"]) ∧
    (2 ≤ n → liabilities n n = (true,true) ∧ liabilities 0 n = (false,true)) := by
  refine ⟨by decide, ?_⟩
  simp [liabilities] <;> omega

end Talmud.SpokenInstructionsAndSplitPurchases
