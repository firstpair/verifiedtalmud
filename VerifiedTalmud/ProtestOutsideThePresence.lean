import VerifiedTalmud.Catalog
/-! 17b:10–14. The first flag marks an owner who fled for his life, the second that he protested. One who fled for his life could not protest, so the possessor is not believed; one who fled over money should have protested, since a protest not in the possessor’s presence counts, and if he did not the claim stands. The first flag marks that both are in the same land (Judea, Transjordan or the Galilee), the second that the owner is with the possessor in the province. Across lands there is no presumptive ownership unless they are together in the province. -/
namespace Talmud.ProtestOutsideThePresence
open Catalog

def paragraph10 : List String := ["ורב", "הונא", "מתניתין", "אתא", "לאשמועינן", "איבעית", "אימא", "רב", "הונא", "דיוקא", "דמתני'", "קאמר", "ואיבעית", "אימא", "אפילו", "הגדיל", "קמ\"ל"]
def paragraph11 : List String := ["וליתנייה", "בדידיה", "ולוקמה", "כגון", "שאכלה", "שתים", "בפניו", "ואחת", "שלא", "בפניו", "וכגון", "שברח"]
def paragraph12 : List String := ["ברח", "מחמת", "מאי", "אי", "דברח", "מחמת", "נפשות", "פשיטא", "דלא", "מהימן", "דלא", "מצי", "מחי", "ואי", "דברח", "מחמת", "ממון", "איבעי", "ליה", "למחויי", "דקי\"ל", "מחאה", "שלא", "בפניו", "הויא", "מחאה"]
def paragraph13 : List String := ["דתנן", "שלש", "ארצות", "לחזקה", "יהודה", "ועבר", "הירדן", "והגליל", "היה", "ביהודה", "והחזיק", "בגליל", "בגליל", "והחזיק", "ביהודה", "אינה", "חזקה", "עד", "שיהא", "עמו", "במדינה"]
def paragraph14 : List String := ["והוינן", "בה", "מאי", "קסבר", "אי", "קסבר", "מחאה", "שלא", "בפניו", "הויא", "מחאה", "אפילו", "ביהודה", "וגליל", "נמי", "ואי", "קסבר", "מחאה", "שלא", "בפניו", "לא", "הויא", "מחאה", "אפילו", "יהודה", "ויהודה", "נמי", "לא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev claimStands (fledForLife protested : Bool) := !fledForLife && !protested
abbrev hazakaAcrossLands (sameLand withHim : Bool) := sameLand || withHim

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 3 = ["ורב", "הונא", "מתניתין"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 50).take 5 = ["מחאה", "שלא", "בפניו", "הויא", "מחאה"]) ∧
    (claimStands true p = false ∧ claimStands false false = true ∧ claimStands false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 70).take 6 = ["אינה", "חזקה", "עד", "שיהא", "עמו", "במדינה"]) ∧
    (hazakaAcrossLands false false = false ∧ hazakaAcrossLands s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ProtestOutsideThePresence
