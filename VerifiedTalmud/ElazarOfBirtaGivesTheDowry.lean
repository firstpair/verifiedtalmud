import VerifiedTalmud.Catalog
/-! 24a:7–8. The flag says the wedding is that of the orphans. Elazar swore that the orphans precede his own daughter. The catalog’s Rabbi Elazar of Bartota is taken to be this Elazar of Birta. He gave everything he had with him except one zuz, with which he bought wheat. -/
namespace Talmud.ElazarOfBirtaGivesTheDowry
open Catalog

def paragraph7 : List String := ["אלעזר", "איש", "בירתא", "כד", "הוו", "חזו", "ליה", "גבאי", "צדקה", "הוו", "טשו", "מיניה", "דכל", "מאי", "דהוה", "גביה", "יהיב", "להו", "יומא", "חד", "הוה", "סליק", "לשוקא", "למיזבן", "נדוניא", "לברתיה", "חזיוהו", "גבאי", "צדקה", "טשו", "מיניה"]
def paragraph8 : List String := ["אזל", "ורהט", "בתרייהו", "אמר", "להו", "אשבעתיכו", "במאי", "עסקיתו", "אמרו", "ליה", "ביתום", "ויתומה", "אמר", "להן", "העבודה", "שהן", "קודמין", "לבתי", "שקל", "כל", "דהוה", "בהדיה", "ויהב", "להו", "פש", "ליה", "חד", "זוזא", "זבן", "ליה", "חיטי", "ואסיק", "שדייה", "באכלבא"]

def words : List String := paragraph7 ++ paragraph8
abbrev priority (orphanWedding : Bool) : Nat := if orphanWedding then 0 else 1
abbrev giver (p : Person) : Bool := decide (p = «rabbi-elazar-b-yehudah-of-bartota»)
abbrev left (had gave : Nat) : Nat := had - gave

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yehudah-of-bartota» then decide ((words.drop 0).take 3 = ["אלעזר", "איש", "בירתא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-yehudah-of-bartota» = true ∧
     (words.drop 45).take 4 = ["העבודה", "שהן", "קודמין", "לבתי"]) ∧
    (priority true < priority false ∧ giver «rabbi-elazar-b-yehudah-of-bartota» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (had gave : Nat) :
    (inPassage «rabbi-elazar-b-yehudah-of-bartota» = true ∧
     (words.drop 55).take 4 = ["פש", "ליה", "חד", "זוזא"]) ∧
    (had = gave + 1 → left had gave = 1) := by
  refine ⟨by decide, ?_⟩
  unfold left
  omega

end Talmud.ElazarOfBirtaGivesTheDowry
