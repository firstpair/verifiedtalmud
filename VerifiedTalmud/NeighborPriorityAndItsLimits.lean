import VerifiedTalmud.Catalog
/-! 108b:1, 108b:3–4, 108b:7, 108b:8–9, 108b:10–11, 108b:12–13, 108b:14–15. At either quality extreme there is a reason to purchase that strip independently. Ordinary quality raises suspicion. Compare Ameimar’s adjacent case where a warranty makes a purported gift look like a sale. Apart from the whole-estate and original-owner cases, the two transfers involving a gentile both displace the neighbor rule. The undertaking for resulting harm attaches to the sale to that purchaser. Tax, support or burial can suffice without a special purchaser, and the listed purchasers suffice without urgency. Rav Ashi supplies a separate mortgage-holder example of a purchaser with an existing connection. Keep the separate town and field preference in its own setting. For equal claims in the next comparisons, encode a scholar ahead of either rival and a close neighbor ahead of the distant relative. Assume the offers are otherwise comparable. Distinguish fetching available funds from having to raise them. Means matter in the former case alone, and unequal payment terms can independently defeat the claim. Compare the separate landowner and holder of structures or palms. In that pair the power to block follows the land. The next comparison independently favors prospective building over planting. A gap for one furrow restores adjacency through a barrier. For a rectangular plot measured in four equal units, the four simultaneous triangular shares conserve the area awarded to one earlier purchaser. -/
namespace Talmud.NeighborPriorityAndItsLimits
open Catalog

set_option maxRecDepth 4096

def paragraph1 : List String := ["ואי", "לא", "איערומי", "קא", "מערים"]
def paragraph3 : List String := ["מכר", "כל", "נכסיו", "לאחד", "לית", "בה", "משום", "דינא", "דבר", "מצרא", "לבעלים", "הראשונים", "לית", "בה", "משום", "דינא", "דבר", "מצרא", "זבן", "מעכו\"ם", "וזבין", "לעכו\"ם", "לית", "בה", "משום", "דינא", "דבר", "מצרא"]
def paragraph4 : List String := ["זבן", "מעכו\"ם", "דאמר", "ליה", "ארי", "אברחי", "לך", "ממצרא", "זבין", "לעכו\"ם", "עכו\"ם", "ודאי", "לאו", "בר", "ועשית", "הישר", "והטוב", "הוא", "שמותי", "ודאי", "משמתינן", "ליה", "עד", "דמקבל", "עליה", "כל", "אונסי", "דאתי", "ליה", "מחמתיה"]
def paragraph7 : List String := ["לכרגא", "ולמזוני", "ולקבורה", "לית", "בה", "משום", "דינא", "דבר", "מצרא", "דאמרי", "נהרדעא", "לכרגא", "למזוני", "ולקבורה", "מזבנינן", "בלא", "אכרזתא", "לאשה", "וליתמי", "ולשותפי", "לית", "בה", "משום", "דינא", "דבר", "מצרא"]
def paragraph8 : List String := ["שכיני", "העיר", "ושכיני", "שדה", "שכיני", "העיר", "קודמין"]
def paragraph9 : List String := ["שכן", "ותלמיד", "חכם", "תלמיד", "חכם", "קודם", "קרוב", "ותלמיד", "חכם", "תלמיד", "חכם", "קודם", "איבעיא", "להו", "שכן", "וקרוב", "מאי", "ת\"ש", "(משלי", "כז,", "י)", "טוב", "שכן", "קרוב", "מאח", "רחוק"]
def paragraph10 : List String := ["הני", "זוזי", "טבי", "והני", "זוזי", "תקולי", "לית", "ביה", "משום", "דינא", "דבר", "מצרא", "הני", "ציירי", "והני", "שרי", "לית", "ביה", "משום", "דינא", "דבר", "מצרא"]
def paragraph11 : List String := ["אמר", "איזיל", "ואטרח", "ואייתי", "זוזי", "לא", "נטרינן", "ליה", "אמר", "איזיל", "אייתי", "זוזי", "חזינן", "אי", "גברא", "דאמיד", "הוא", "דאזיל", "ומייתי", "זוזי", "נטרינן", "ליה", "ואי", "לא", "לא", "נטרינן", "ליה"]
def paragraph12 : List String := ["ארעא", "דחד", "ובתי", "דחד", "מרי", "ארעא", "מעכב", "אמרי", "בתי", "מרי", "בתי", "לא", "מעכב", "אמרי", "דארעא", "ארעא", "דחד", "ודיקלי", "דחד", "מרי", "דארעא", "מצי", "מעכב", "אמרי", "דיקלי", "מרי", "דיקלי", "לא", "מצי", "מעכב", "אמרי", "דארעא"]
def paragraph13 : List String := ["ארעא", "לבתי", "וארעא", "לזרעא", "ישוב", "עדיף", "ולית", "בה", "משום", "דינא", "דבר", "מצרא"]
def paragraph14 : List String := ["אפסיק", "משוניתא", "או", "ריכבא", "דדיקלא", "חזינא", "אם", "יכול", "להכניס", "בה", "אפילו", "תלם", "אחד", "אית", "בה", "משום", "דינא", "דבר", "מצרא", "ואי", "לא", "לית", "בה", "משום", "דינא", "דבר", "מצרא"]
def paragraph15 : List String := ["הני", "ד'", "בני", "מצרני", "דקדים", "חד", "מינייהו", "וזבין", "זביניה", "זביני", "ואי", "כולהו", "אתו", "בהדי", "הדדי", "פלגו", "לה", "בקרנזיל:"]
def context108bp2 : List String := ["מתנה", "לית", "בה", "משום", "דינא", "דבר", "מצרא", "אמר", "אמימר", "אי", "כתב", "ליה", "אחריות", "אית", "בה", "משום", "דינא", "דבר", "מצרא"]
def context108bp5 : List String := ["משכנתא", "לית", "בה", "משום", "דינא", "דבר", "מצרא", "דאמר", "רב", "אשי", "אמרו", "לי", "סבי", "דמתא", "מחסיא", "מאי", "משכנתא", "דשכונה", "גביה", "מאי", "נפקא", "מינה", "לדינא", "דבר", "מצרא"]
def context108ap15 : List String := ["זבין", "ליה", "גריוא", "דארעא", "במיצעא", "נכסיה", "חזינן", "אי", "עידית", "היא", "אי", "זיבורית", "היא", "זביניה", "זביני"]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph4 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15

def suspect (superior inferior : Bool) := !(superior || inferior)
def outsider (fromOther toOther : Bool) := fromOther || toOther
def rank (scholar neighbor : Bool) : Nat := if scholar then 2 else if neighbor then 1 else 0
def ordinary (urgent specialBuyer : Bool) := !urgent && !specialBuyer
def waitFor (comparable readilyAvailable solvent : Bool) := comparable && readilyAvailable && solvent
def block (land holderOfBuilding : Bool) := land && !holderOfBuilding
def adjoining (furrows : Nat) := decide (furrows > 0)
def portion (simultaneous : Bool) (quarter : Nat) := if simultaneous then quarter else 4 * quarter

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((context108bp2.drop 7).take 2 = ["אמר", "אמימר"]) else
  if p = «rav-ashi» then decide ((context108bp5.drop 7).take 3 = ["דאמר", "רב", "אשי"]) else
  false

theorem middlePlot (fine poor : Bool) :
    (inPassage «amemar» = true ∧
     (context108ap15.drop 7).take 8 = ["אי", "עידית", "היא", "אי", "זיבורית", "היא", "זביניה", "זביני"] ∧
     (words.drop 0).take 5 = ["ואי", "לא", "איערומי", "קא", "מערים"]) ∧
    (suspect fine poor = true ↔ fine = false ∧ poor = false) := by
  refine ⟨by decide, ?_⟩
  cases fine <;> cases poor <;> decide

theorem undertaking (selling : Bool) :
    ((words.drop 5).take 10 = ["מכר", "כל", "נכסיו", "לאחד", "לית", "בה", "משום", "דינא", "דבר", "מצרא"] ∧
     (words.drop 55).take 8 = ["עד", "דמקבל", "עליה", "כל", "אונסי", "דאתי", "ליה", "מחמתיה"]) ∧
    (outsider (!selling) selling = true ∧ (outsider (!selling) selling ≠ selling ↔ selling = false)) := by
  refine ⟨by decide, ?_⟩
  cases selling <;> decide

theorem urgent (urgent special : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 63).take 9 = ["לכרגא", "ולמזוני", "ולקבורה", "לית", "בה", "משום", "דינא", "דבר", "מצרא"] ∧
     (words.drop 80).take 9 = ["לאשה", "וליתמי", "ולשותפי", "לית", "בה", "משום", "דינא", "דבר", "מצרא"]) ∧
    (ordinary urgent special = false ↔ urgent = true ∨ special = true) := by
  refine ⟨by decide, ?_⟩
  cases urgent <;> cases special <;> decide

theorem preference :
    ((words.drop 93).take 3 = ["שכיני", "העיר", "קודמין"] ∧
     (words.drop 117).take 5 = ["טוב", "שכן", "קרוב", "מאח", "רחוק"]) ∧
    (rank true false > rank false true ∧ rank false true > rank false false ∧ rank true false > rank false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem money (equal ready : Bool) :
    ((words.drop 134).take 4 = ["הני", "ציירי", "והני", "שרי"] ∧
     (words.drop 157).take 9 = ["אי", "גברא", "דאמיד", "הוא", "דאזיל", "ומייתי", "זוזי", "נטרינן", "ליה"]) ∧
    (waitFor equal ready true ≠ waitFor equal ready false ↔ equal = true ∧ ready = true) := by
  refine ⟨by decide, ?_⟩
  cases equal <;> cases ready <;> decide

theorem land (land : Bool) :
    ((words.drop 180).take 6 = ["מרי", "בתי", "לא", "מעכב", "אמרי", "דארעא"] ∧
     (words.drop 203).take 6 = ["ארעא", "לבתי", "וארעא", "לזרעא", "ישוב", "עדיף"]) ∧
    (block land (!land) = land ∧ block true false ≠ block false true) := by
  refine ⟨by decide, ?_⟩
  cases land <;> decide

theorem division (f q : Nat) :
    ((words.drop 221).take 7 = ["אם", "יכול", "להכניס", "בה", "אפילו", "תלם", "אחד"] ∧
     (words.drop 252).take 8 = ["ואי", "כולהו", "אתו", "בהדי", "הדדי", "פלגו", "לה", "בקרנזיל:"]) ∧
    ((adjoining f = true ↔ 1 ≤ f) ∧ 4 * portion true q = portion false q) := by
  refine ⟨by decide, ?_⟩
  simp [adjoining, portion]
  omega

end Talmud.NeighborPriorityAndItsLimits
