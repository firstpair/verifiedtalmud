import VerifiedTalmud.Catalog
/-! 47a:1, 47a:9–10, 47a:11. Under Rava’s common-ownership explanation take damages in four equal units and sufficient animal value. Without the cow the stated recovery falls to half of the earlier half payment. Use the anonymous mishna for damage to the goods and injury from them respectively, before later qualifications. Permission switches the party bearing the stated risk. Read across the page and isolate injury to the introduced ox by the householder’s animal. In the initial rule his liability depends on permission. -/
namespace Talmud.CowAndUninvitedGoods
open Catalog

def paragraph1 : List String := ["ליתא", "לפרה", "משתלם", "רביע", "נזק", "מולד"]
def paragraph9 : List String := ["מתני׳", "הקדר", "שהכניס", "קדרותיו", "לחצר", "בעל", "הבית", "שלא", "ברשות", "ושברה", "בהמתו", "של", "בעל", "הבית", "פטור", "ואם", "הוזקה", "בהן", "בעל", "הקדרות", "חייב", "ואם", "הכניס", "ברשות", "בעל", "החצר", "חייב"]
def paragraph10 : List String := ["הכניס", "פירותיו", "לחצר", "בעה\"ב", "שלא", "ברשות", "ואכלתן", "בהמתו", "של", "בעל", "הבית", "פטור", "ואם", "הוזקה", "בהן", "בעל", "הפירות", "חייב", "ואם", "הכניס", "ברשות", "בעל", "החצר", "חייב"]
def paragraph11 : List String := ["הכניס", "שורו", "לחצר", "בעל", "הבית", "שלא"]

def words : List String := paragraph1 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context46bp15 : List String := ["אמר", "רבא", "אטו", "אחד", "מארבעה", "בנזק", "ואחד", "משמנה", "בנזק", "קתני", "חצי", "נזק", "ורביע", "נזק", "קתני", "אלא", "אמר", "רבא", "לעולם", "בפרה", "וולד", "דחד", "והכי", "קאמרינן", "איתה", "לפרה", "משתלם", "חצי", "נזק", "מפרה"]
def context47bp1 : List String := ["ברשות", "ונגחו", "שורו", "של", "בעל", "הבית", "או", "שנשכו", "כלבו", "של", "בעל", "הבית", "פטור", "נגח", "הוא", "שורו", "של", "בעל", "הבית", "חייב", "נפל", "לבורו", "והבאיש", "מימיו", "חייב", "היה", "אביו", "או", "בנו", "לתוכו", "משלם", "את", "הכופר", "ואם", "הכניס", "ברשות", "בעל", "החצר", "חייב"]
def recovery (cowPresent : Bool) (quarter : Nat) := if cowPresent then 2 * quarter else quarter
def ownerLiable (invited : Bool) := invited
def responsibility (invited : Bool) := (ownerLiable invited,!invited)
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context46bp15.drop 15).take 7 = ["אלא", "אמר", "רבא", "לעולם", "בפרה", "וולד", "דחד"]) else
  false

theorem fallback (q : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["ליתא", "לפרה", "משתלם", "רביע", "נזק", "מולד"]) ∧
    (recovery false q + recovery false q = recovery true q) := by
  refine ⟨by decide, ?_⟩
  simp [recovery]; omega

theorem potsAndProduce (permission : Bool) :
    ((words.drop 7).take 3 = ["הקדר", "שהכניס", "קדרותיו"] ∧
     (words.drop 33).take 2 = ["הכניס", "פירותיו"]) ∧
    (responsibility permission = (permission,!permission)) := by
  refine ⟨by decide, ?_⟩
  cases permission <;> decide

theorem ox  :
    ((words.drop 57).take 6 = ["הכניס", "שורו", "לחצר", "בעל", "הבית", "שלא"]) ∧
    (((context47bp1.drop 0).take 6 = ["ברשות", "ונגחו", "שורו", "של", "בעל", "הבית"] ∧ (context47bp1.drop 33).take 6 = ["ואם", "הכניס", "ברשות", "בעל", "החצר", "חייב"]) ∧ (ownerLiable false = false ∧ ownerLiable true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CowAndUninvitedGoods
