import VerifiedTalmud.Catalog
/-! 21a:17. For one who has already prayed and adds nothing new, restrict Shmuel’s first teaching hypothetically to an ongoing repetition in the same setting. The second covers a fresh opportunity with a congregation after private prayer. In Rav Yehuda’s report from Shmuel, the injunction to refrain before starting need not imply interruption. On these restricted readings each rule has a separate witness. -/
namespace Talmud.TwoWarningsAboutRepeatingPrayer
open Catalog

def words : List String := ["וצריכא", "דאי", "אשמעינן", "קמייתא", "ה\"מ", "יחיד", "ויחיד"]

def context21ap14 : List String := ["ואמר", "רב", "יהודה", "אמר", "שמואל", "היה", "עומד", "בתפלה", "ונזכר", "שהתפלל", "פוסק", "ואפילו", "באמצע", "ברכה", "איני", "והאמר", "רב", "נחמן", "כי", "הוינן", "בי", "רבה", "בר", "אבוה", "בען", "מיניה", "הני", "בני", "בי", "רב", "דטעו", "ומדכרי", "דחול", "בשבת", "מהו", "שיגמרו", "ואמר", "לן", "גומרין", "כל", "אותה", "ברכה"]
def context21ap16 : List String := ["ואמר", "רב", "יהודה", "אמר", "שמואל", "התפלל", "ונכנס", "לביהכ\"נ", "ומצא", "צבור", "שמתפללין", "אם", "יכול", "לחדש", "בה", "דבר", "יחזור", "ויתפלל", "ואם", "לאו", "אל", "יחזור", "ויתפלל"]
def context21bp1 : List String := ["או", "צבור", "וצבור", "אבל", "יחיד", "לגבי", "צבור", "כמאן", "דלא", "צלי", "דמי", "קמ\"ל", "ואי", "אשמעינן", "הכא", "משום", "דלא", "אתחיל", "בה", "אבל", "התם", "דאתחיל", "בה", "אימא", "לא", "צריכא"]
def stop (inProgress newGroup : Bool) := inProgress && !newGroup
def decline (inProgress newGroup : Bool) := !inProgress && newGroup
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context21ap14.drop 0).take 3 = ["ואמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context21ap16.drop 3).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (started joined : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["וצריכא", "דאי", "אשמעינן", "קמייתא"] ∧
     (words.drop 5).take 2 = ["יחיד", "ויחיד"]) ∧
    (((context21ap14.drop 8).take 6 = ["ונזכר", "שהתפלל", "פוסק", "ואפילו", "באמצע", "ברכה"] ∧ (context21ap16.drop 11).take 12 = ["אם", "יכול", "לחדש", "בה", "דבר", "יחזור", "ויתפלל", "ואם", "לאו", "אל", "יחזור", "ויתפלל"] ∧ (context21bp1.drop 3).take 9 = ["אבל", "יחיד", "לגבי", "צבור", "כמאן", "דלא", "צלי", "דמי", "קמ\"ל"]) ∧ (decline started joined = true → stop started joined = false ∧ started = false ∧ joined = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases started <;> cases joined <;> decide

theorem consequence (started joined : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 1 = ["וצריכא"]) ∧
    (((context21ap14.drop 8).take 6 = ["ונזכר", "שהתפלל", "פוסק", "ואפילו", "באמצע", "ברכה"] ∧ (context21ap16.drop 11).take 12 = ["אם", "יכול", "לחדש", "בה", "דבר", "יחזור", "ויתפלל", "ואם", "לאו", "אל", "יחזור", "ויתפלל"] ∧ (context21bp1.drop 19).take 7 = ["אבל", "התם", "דאתחיל", "בה", "אימא", "לא", "צריכא"]) ∧ ((stop started joined = true ∨ decline started joined = true) ↔ started ≠ joined)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases started <;> cases joined <;> decide

end Talmud.TwoWarningsAboutRepeatingPrayer
