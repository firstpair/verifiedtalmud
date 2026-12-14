import VerifiedTalmud.Catalog
/-! 43b:11–14. The flag marks a protruding seal. Wearing and sealing are permitted in opposite cases. The answer about the synagogue in Nehardea turns on the presence of many people, and the same is said of Rabban Gamliel as Nasi. -/
namespace Talmud.SignetRingSuspicion
open Catalog

def paragraph11 : List String := ["והא", "רב", "יהודה", "דאחרים", "עשו", "לו", "וא\"ל", "שמואל", "לרב", "יהודה", "שיננא", "סמי", "עיניה", "דדין"]
def paragraph12 : List String := ["התם", "בחותמו", "בולט", "ומשום", "חשדא", "דתניא", "טבעת", "שחותמה", "בולט", "אסור", "להניחה", "ומותר", "לחתום", "בה", "חותמה", "שוקע", "מותר", "להניחה", "ואסור", "לחתום", "בה"]
def paragraph13 : List String := ["ומי", "חיישינן", "לחשדא", "והא", "בי", "כנישתא", "דשף", "ויתיב", "בנהרדעא", "דאוקמי", "ביה", "אנדרטא", "והוו", "עיילי", "ביה", "אבוה", "דשמואל", "ולוי", "ומצלו", "בגויה", "ולא", "חיישי", "לחשדא", "רבים", "שאני"]
def paragraph14 : List String := ["והא", "רבן", "גמליאל", "דיחיד", "הוה", "כיון", "דנשיא", "הוא", "שכיחי", "רבים", "גביה", "ואיבעית", "אימא", "דפרקים", "הואי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev mayWear (protruding : Bool) := !protruding
abbrev maySeal (protruding : Bool) := protruding
abbrev suspected (many : Bool) := !many

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["והא", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 3 = ["שמואל", "לרב", "יהודה"]) else
  if p = «avuha-di-shmuel» then decide ((words.drop 50).take 2 = ["אבוה", "דשמואל"]) else
  if p = «levi-b-sisi» then decide ((words.drop 52).take 1 = ["ולוי"]) else
  if p = «rabban-gamliel» then decide ((words.drop 61).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 20).take 15 = ["טבעת", "שחותמה", "בולט", "אסור", "להניחה", "ומותר", "לחתום", "בה", "חותמה", "שוקע", "מותר", "להניחה", "ואסור", "לחתום", "בה"]) ∧
    (mayWear p ≠ maySeal p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 58).take 2 = ["רבים", "שאני"] ∧
     (words.drop 65).take 6 = ["כיון", "דנשיא", "הוא", "שכיחי", "רבים", "גביה"]) ∧
    (suspected m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SignetRingSuspicion
