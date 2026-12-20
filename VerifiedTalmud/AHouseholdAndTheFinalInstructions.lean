import VerifiedTalmud.Catalog
/-! 103a:3, 103a:19, 103a:21, 103a:33. Rav Avira answers Ravina by contrasting extra milling with a second meal. Even with personal needs fully met, the owner can use additional flour by storing or selling it. Leave aside the renter’s other work. Use Rav Huna’s shared-household saving, capped at the individual cost. If she chooses to stay in her father’s home, the cost difference is exactly that saving. The answer allows the lower rate at which the shared household could support her. This rate stays positive as long as the saving is smaller than the standalone cost. After the request concerning eulogies, Rabbi Yehuda HaNasi gives directions about resuming study and names Shimon as sage, Gamliel as Nasi and Ḥanina bar Ḥama to preside. Use three distinct identifiers for those assignments, without claiming they took effect immediately. -/
namespace Talmud.AHouseholdAndTheFinalInstructions
open Catalog

def paragraph3 : List String := ["ההוא", "גברא", "דאוגר", "ליה", "ריחיא", "לחבריה", "לטחינה", "לסוף", "איעתר", "זבין", "ריחיא", "וחמרא"]
def paragraph19 : List String := ["אמרה", "אי", "אפשי:"]
def paragraph21 : List String := ["וליתבו", "לה", "לפי", "ברכת", "הבית", "ה\"נ"]
def paragraph33 : List String := ["אמר", "להן", "לחכמי", "ישראל", "אני", "צריך", "נכנסו", "אצלו", "חכמי", "ישראל", "אמר", "להן", "אל", "תספדוני", "בעיירות"]
def context103ap5 : List String := ["סבר", "רבינא", "למימר", "היינו", "מתניתין", "לא", "יאמרו", "שניהם", "הרי", "אנו", "זנין", "אותה", "כאחד", "אלא", "אחד", "זנה", "ואחד", "נותן", "לה", "דמי", "מזונות"]
def context103ap6 : List String := ["א\"ל", "רב", "עוירא", "מי", "דמי", "התם", "חד", "כריסא", "אית", "לה", "תרתי", "כריסתא", "לית", "לה", "הכא", "מצי", "א\"ל", "טחון", "וזבין", "טחון", "ואותיב"]
def context103ap4 : List String := ["אמר", "ליה", "עד", "האידנא", "הוה", "טחיננא", "גבך", "השתא", "הב", "לי", "אגרא", "א\"ל", "מיטחן", "טחיננא", "לך"]
def context103ap20 : List String := ["וליתבו", "לה", "כי", "יתבה", "התם", "מסייע", "ליה", "לרב", "הונא", "דאמר", "רב", "הונא", "ברכת", "הבית", "ברובה"]
def context103ap25 : List String := ["ת\"ר", "בשעת", "פטירתו", "של", "רבי", "אמר", "לבני", "אני", "צריך", "נכנסו", "בניו", "אצלו", "אמר", "להם", "הזהרו", "בכבוד", "אמכם", "נר", "יהא", "דלוק", "במקומו", "שולחן", "יהא", "ערוך", "במקומו", "מטה", "תהא", "מוצעת", "במקומה", "יוסף", "חפני", "שמעון", "אפרתי", "הם", "שמשוני", "בחיי", "והם", "ישמשוני", "במותי:"]
def context103bp1 : List String := ["והושיבו", "ישיבה", "לאחר", "שלשים", "יום", "שמעון", "בני", "חכם", "גמליאל", "בני", "נשיא", "חנינא", "בר", "חמא", "ישב", "בראש:"]
def words : List String := paragraph3 ++ paragraph19 ++ paragraph21 ++ paragraph33

inductive Appointee where
  | shimon | gamliel | hanina
  deriving DecidableEq
open Appointee
def useSurplus (store sell : Bool) := store || sell
def householdCost (alone savings : Nat) := alone - savings
def role : Appointee → Nat
  | shimon => 1
  | gamliel => 2
  | hanina => 3

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context103ap5.drop 0).take 2 = ["סבר", "רבינא"]) else
  if p = «rav-avira» then decide ((context103ap6.drop 1).take 2 = ["רב", "עוירא"]) else
  if p = «rav-huna» then decide ((context103ap20.drop 9).take 3 = ["דאמר", "רב", "הונא"]) else
  if p = «rabi» then decide ((context103ap25.drop 1).take 4 = ["בשעת", "פטירתו", "של", "רבי"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((context103bp1.drop 5).take 3 = ["שמעון", "בני", "חכם"]) else
  if p = «rabban-gamliel-b-rabbi-(iii)» then decide ((context103bp1.drop 8).take 3 = ["גמליאל", "בני", "נשיא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((context103bp1.drop 11).take 5 = ["חנינא", "בר", "חמא", "ישב", "בראש:"]) else
  false

theorem mill (s v : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-avira» = true ∧
     (context103ap4.drop 7).take 4 = ["השתא", "הב", "לי", "אגרא"] ∧
     (context103ap6.drop 17).take 4 = ["טחון", "וזבין", "טחון", "ואותיב"] ∧
     (words.drop 2).take 5 = ["דאוגר", "ליה", "ריחיא", "לחבריה", "לטחינה"] ∧
     (words.drop 9).take 3 = ["זבין", "ריחיא", "וחמרא"]) ∧
    (useSurplus s v = false ↔ s = false ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

theorem ownHouse (c s : Nat) :
    (inPassage «rav-huna» = true ∧
     (context103ap20.drop 12).take 3 = ["ברכת", "הבית", "ברובה"] ∧
     (words.drop 12).take 3 = ["אמרה", "אי", "אפשי:"]) ∧
    (s ≤ c → c - householdCost c s = s) := by
  refine ⟨by decide, ?_⟩
  unfold householdCost
  omega

theorem allowance (c s : Nat) :
    (inPassage «rav-huna» = true ∧
     (context103ap20.drop 12).take 3 = ["ברכת", "הבית", "ברובה"] ∧
     (words.drop 15).take 6 = ["וליתבו", "לה", "לפי", "ברכת", "הבית", "ה\"נ"]) ∧
    (0 < householdCost c s ↔ s < c) := by
  refine ⟨by decide, ?_⟩
  unfold householdCost
  omega

theorem distinctOffices (x y : Appointee) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rabban-gamliel-b-rabbi-(iii)» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (context103bp1.drop 0).take 5 = ["והושיבו", "ישיבה", "לאחר", "שלשים", "יום"] ∧
     (words.drop 21).take 6 = ["אמר", "להן", "לחכמי", "ישראל", "אני", "צריך"] ∧
     (words.drop 33).take 3 = ["אל", "תספדוני", "בעיירות"]) ∧
    (role x = role y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.AHouseholdAndTheFinalInstructions
