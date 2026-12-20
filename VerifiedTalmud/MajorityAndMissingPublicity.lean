import VerifiedTalmud.Catalog
/-! 92b:4–6, 92b:7–8, 92b:9, 92b:10–11. Compare a conceded hundred with the two hundred due on proof of a first marriage. Assuming a favorable majority always sufficed as proposed against Rav, the outcome would change only without proof. Ravina’s initial formulation would make a first marriage without publicity impossible even when the witnesses attest to it. Take a sample of n public and one unpublicized first marriage. For n at least two, publicity is a strict majority while the unpublicized case is consistent with the revised statement. The continuation proposes a universal premise for the first clause of this historical slave-sale example. In a nonempty group unanimity entails a strict majority, leaving no minority exception to adjudicate. This checks only the proposed inference. -/
namespace Talmud.MajorityAndMissingPublicity
open Catalog

def paragraph4 : List String := ["(סימן", "אשה", "ועבד", "שור", "שורין", "ופירות):"]
def paragraph5 : List String := ["מיתיבי", "האשה", "שנתאלמנה", "או", "נתגרשה", "והיא", "אומרת", "בתולה", "נישאתי", "והוא", "אומר", "לא", "כי", "אלא", "אלמנה", "נשאתיך", "אם", "יש", "עדים", "שיצאה", "בהינומא", "וראשה", "פרוע", "כתובתה", "מאתים"]
def paragraph6 : List String := ["טעמא", "דאיכא", "עדים", "הא", "ליכא", "עדים", "לא", "ואמאי", "לימא", "הלך", "אחר", "רוב", "הנשים", "ורוב", "נשים", "בתולות", "נישאות"]
def paragraph7 : List String := ["אמר", "רבינא", "משום", "דאיכא", "למימר", "רוב", "נשים", "בתולות", "נישאות", "ומיעוט", "אלמנות", "וכל", "הנישאת", "בתולה", "יש", "לה", "קול", "וזו", "הואיל", "ואין", "לה", "קול", "איתרע", "לה", "רובא"]
def paragraph8 : List String := ["אי", "כל", "הנישאות", "בתולות", "יש", "להן", "קול", "כי", "איכא", "עדים", "מאי", "הוי", "מדלית", "לה", "קול", "סהדי", "שקרי", "נינהו"]
def paragraph9 : List String := ["אלא", "רוב", "הנישאות", "בתולות", "יש", "להן", "קול", "וזו", "הואיל", "ואין", "לה", "קול", "איתרע", "לה", "רובא"]
def paragraph10 : List String := ["ת\"ש", "המוכר", "עבד", "לחברו", "ונמצא", "גנב", "או", "קוביוסטוס", "הגיעו", "לסטים", "מזויין", "או", "מוכתב", "למלכות", "אומר", "לו", "הרי", "שלך", "לפניך"]
def paragraph11 : List String := ["רישא"]
def context92bp3 : List String := ["רב", "אמר", "הרי", "זה", "מקח", "טעות", "בתר", "רובא", "אזלינן", "ורובא", "לרדיא", "זבני", "ושמואל", "אמר", "לך", "כי", "אזלינן", "בתר", "רובא", "באיסורא", "בממונא", "לא:"]
def context93ap1 : List String := ["מאי", "טעמא", "לאו", "משום", "דרובא", "הכי", "איתנהו"]
def context93ap2 : List String := ["לא", "כולהו", "הכי", "איתנהו"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11

def awarded (proofOfFirst : Bool) : Nat := if proofOfFirst then 200 else 100
def consistent (universal announces first : Bool) := !universal || !first || announces

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context92bp3.drop 0).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((context92bp3.drop 12).take 2 = ["ושמואל", "אמר"]) else
  if p = «ravina-(i)» then decide ((words.drop 48).take 2 = ["אמר", "רבינא"]) else
  false

theorem challenge (evidence : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["(סימן", "אשה", "ועבד", "שור", "שורין", "ופירות):"] ∧
     (words.drop 22).take 9 = ["אם", "יש", "עדים", "שיצאה", "בהינומא", "וראשה", "פרוע", "כתובתה", "מאתים"] ∧
     (words.drop 39).take 5 = ["לימא", "הלך", "אחר", "רוב", "הנשים"]) ∧
    ((awarded evidence ≠ awarded true ↔ evidence = false)) := by
  refine ⟨by decide, ?_⟩
  cases evidence <;> decide

theorem tooStrong (first : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 59).take 6 = ["וכל", "הנישאת", "בתולה", "יש", "לה", "קול"] ∧
     (words.drop 85).take 6 = ["מדלית", "לה", "קול", "סהדי", "שקרי", "נינהו"]) ∧
    ((consistent true false first = false ↔ first = true)) := by
  refine ⟨by decide, ?_⟩
  cases first <;> decide

theorem weakened (n : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 91).take 7 = ["אלא", "רוב", "הנישאות", "בתולות", "יש", "להן", "קול"] ∧
     (words.drop 103).take 3 = ["איתרע", "לה", "רובא"]) ∧
    (2 ≤ n → (n+1 < 2*n ∧ consistent false false true = true)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact ⟨by omega, by decide⟩

theorem secondExample (total casesFor : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (context93ap1.drop 0).take 7 = ["מאי", "טעמא", "לאו", "משום", "דרובא", "הכי", "איתנהו"] ∧
     (context93ap2.drop 0).take 4 = ["לא", "כולהו", "הכי", "איתנהו"] ∧
     (words.drop 110).take 5 = ["ונמצא", "גנב", "או", "קוביוסטוס", "הגיעו"] ∧
     (words.drop 125).take 1 = ["רישא"]) ∧
    (0 < total → casesFor = total → total < 2*casesFor ∧ total - casesFor = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MajorityAndMissingPublicity
