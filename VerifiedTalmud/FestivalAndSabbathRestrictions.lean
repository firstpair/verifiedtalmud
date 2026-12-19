import VerifiedTalmud.Catalog
/-! 36b:1, 36b:3, 36b:8–9, 36b:10–11, 36b:12, 36b:17–18. The revised reading requires avoiding a trap even for a kind not ordinarily hunted. Rav Ashi offers a distinct account of the weather and honey in the hive. Emptying the full vessel restores its entire capacity at each repetition. The following exchange of Abaye and Rabbah concerns the separate millhouse problem. Count climbing, riding, swimming, clapping, striking and dancing as six entries of the first group. Treat separation of teruma and tithe as one listed action, giving four optional and four mitzva-related entries. For this comparison only, mark the exception for preparation of food on a festival. The enumerated restrictions apply on both days. In order, the explanations supply a better qualified judge and a man who already has a wife and children. The second answer is completed on 37a. -/
namespace Talmud.FestivalAndSabbathRestrictions
open Catalog

def paragraph1 : List String := ["אלא", "אימא", "ובלבד", "שלא", "יעשנה", "מצודה", "פשיטא", "מהו", "דתימא", "במינו", "נצוד", "אסור", "שלא", "במינו", "נצוד", "מותר", "קמ\"ל"]
def paragraph3 : List String := ["ונותנין", "כלי", "תחת", "הדלף", "בשבת:", "תנא", "אם", "נתמלא", "הכלי", "שופך", "ושונה", "ואינו", "נמנע"]
def paragraph8 : List String := ["מתני׳", "כל", "שחייבין", "עליו", "משום", "שבות", "משום", "רשות", "משום", "מצוה", "בשבת", "חייבין", "עליו", "ביו\"ט"]
def paragraph9 : List String := ["ואלו", "הן", "משום", "שבות", "לא", "עולין", "באילן", "ולא", "רוכבין", "על", "גבי", "בהמה", "ולא", "שטין", "על", "פני", "המים", "ולא", "מטפחין", "ולא", "מספקין", "ולא", "מרקדין"]
def paragraph10 : List String := ["ואלו", "הן", "משום", "רשות", "לא", "דנין", "ולא", "מקדשין", "ולא", "חולצין", "ולא", "מיבמין"]
def paragraph11 : List String := ["ואלו", "הן", "משום", "מצוה", "לא", "מקדישין", "ולא", "מעריכין", "ולא", "מחרימין", "ולא", "מגביהין", "תרומה", "ומעשר"]
def paragraph12 : List String := ["כל", "אלו", "ביו\"ט", "אמרו", "קל", "וחומר", "בשבת", "אין", "בין", "יו\"ט", "לשבת", "אלא", "אוכל", "נפש", "בלבד:"]
def paragraph17 : List String := ["ואלו", "הן", "משום", "רשות", "לא", "דנין:", "והא", "מצוה", "קעביד", "לא", "צריכא", "דאיכא", "דעדיף", "מיניה:"]
def paragraph18 : List String := ["ולא", "מקדשין:", "והא", "מצוה", "קעביד", "לא", "צריכא"]

def words : List String := paragraph1 ++ paragraph3 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph17 ++ paragraph18
def context36bp2 : List String := ["רב", "אשי", "אמר", "מי", "קתני", "בימות", "החמה", "ובימות", "הגשמים", "בחמה", "מפני", "החמה", "ובגשמים", "מפני", "הגשמים", "קתני", "ביומי", "ניסן", "וביומי", "תשרי", "דאיכא", "חמה", "ואיכא", "גשמים", "ואיכא", "דבש:"]
def context36bp4 : List String := ["בי", "רחיא", "דאביי", "דלוף", "אתא", "לקמיה", "דרבה", "אמר", "ליה", "זיל", "עייליה", "לפוריך", "להתם", "דלהוי", "כגרף", "של", "רעי", "ואפקיה"]
def context36ap22 : List String := ["לעולם", "כולה", "רבי", "יהודה", "היא", "והכא", "במאי", "עסקינן", "דאית", "ביה", "כוי", "ולא", "תימא", "לרבי", "יהודה", "ובלבד", "שלא", "יתכוין", "לצוד"]
def context37ap1 : List String := ["דאית", "ליה", "אשה", "ובנים:"]
def validCover (traps _hunted : Bool) := !traps
def emptyAndReplace (full : Nat) := full - full
def groups : List Nat := [6,4,4]
def restriction (festival food : Bool) := !(festival && food)
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context36bp2.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «abaye» then decide ((context36bp4.drop 2).take 2 = ["דאביי", "דלוף"]) else
  if p = «rabbah-b-nachmani» then decide ((context36bp4.drop 5).take 2 = ["לקמיה", "דרבה"]) else
  false

theorem hive (traps hunted : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 2).take 4 = ["ובלבד", "שלא", "יעשנה", "מצודה"] ∧
     (words.drop 12).take 5 = ["שלא", "במינו", "נצוד", "מותר", "קמ\"ל"]) ∧
    (((context36ap22.drop 15).take 4 = ["ובלבד", "שלא", "יתכוין", "לצוד"]) ∧ (validCover traps hunted = !traps)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases traps <;> cases hunted <;> decide

theorem leak (n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 23).take 7 = ["אם", "נתמלא", "הכלי", "שופך", "ושונה", "ואינו", "נמנע"]) ∧
    (emptyAndReplace n = 0 ∧ n - emptyAndReplace n = n) := by
  refine ⟨by decide, ?_⟩
  simp [emptyAndReplace]

theorem firstGroup  :
    ((words.drop 34).take 6 = ["משום", "שבות", "משום", "רשות", "משום", "מצוה"] ∧
     (words.drop 48).take 3 = ["לא", "עולין", "באילן"] ∧
     (words.drop 61).take 6 = ["ולא", "מטפחין", "ולא", "מספקין", "ולא", "מרקדין"]) ∧
    (groups.head? = some (["climb","ride","swim","clap","strike","dance"] : List String).length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem otherGroups  :
    ((words.drop 71).take 8 = ["לא", "דנין", "ולא", "מקדשין", "ולא", "חולצין", "ולא", "מיבמין"] ∧
     (words.drop 83).take 10 = ["לא", "מקדישין", "ולא", "מעריכין", "ולא", "מחרימין", "ולא", "מגביהין", "תרומה", "ומעשר"]) ∧
    (groups.drop 1 = [4,4] ∧ groups.sum = 14) := by
  refine ⟨by decide, ?_⟩
  decide

theorem food (festival food : Bool) :
    ((words.drop 93).take 4 = ["כל", "אלו", "ביו\"ט", "אמרו"] ∧
     (words.drop 100).take 8 = ["אין", "בין", "יו\"ט", "לשבת", "אלא", "אוכל", "נפש", "בלבד:"]) ∧
    (restriction festival false = true ∧ (restriction festival food = false ↔ festival = true ∧ food = true)) := by
  refine ⟨by decide, ?_⟩
  cases festival <;> cases food <;> decide

theorem optionalActs  :
    ((words.drop 119).take 3 = ["דאיכא", "דעדיף", "מיניה:"] ∧
     (words.drop 122).take 5 = ["ולא", "מקדשין:", "והא", "מצוה", "קעביד"]) ∧
    (((context37ap1.drop 0).take 4 = ["דאית", "ליה", "אשה", "ובנים:"]) ∧ ([("judging","better judge"),("betrothal","wife and children")].map Prod.snd = ["better judge","wife and children"])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FestivalAndSabbathRestrictions
