import VerifiedTalmud.Catalog
/-! 20b:13–14. A hole hollowed by water, creeping animals or salt, a ledge of stones or a pile of beams forms a tent over impurity. The first flag is that a person made it; the second that Rabbi Yehuda's view is followed. Rabbi Yehuda says that any tent not made by human hands is not a tent; so under his view only what a person made counts. He is taken to be the Tanna Rabbi Yehuda bar Ilai. -/
namespace Talmud.TentNotMadeByHumanHands
open Catalog

def paragraph13 : List String := ["תנן", "התם", "אחד", "חור", "שחררוהו", "מים", "או", "שרצים", "או", "שאכלתו", "מלחת", "וכן", "מדבך", "אבנים", "וכן", "סואר", "של", "קורות", "מאהיל", "על", "הטומאה"]
def paragraph14 : List String := ["רבי", "יהודה", "אומר", "כל", "אהל", "שאינו", "עשוי", "בידי", "אדם", "אינו", "אהל", "מאי", "טעמא", "דרבי", "יהודה"]

def words : List String := paragraph13 ++ paragraph14
abbrev isTent (manMade rabbiYehuda : Bool) : Bool := manMade || !rabbiYehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 3 = ["מאהיל", "על", "הטומאה"]) ∧
    (isTent false false = true ∧ isTent true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 2 = ["אינו", "אהל"]) ∧
    (isTent m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TentNotMadeByHumanHands
