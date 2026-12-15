import VerifiedTalmud.Catalog
/-! 144a:6. The flags mark that the son is the eldest, that the bride is a virgin, that she is his first wife and that he is the first son married. The son acquires the house. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. Same flags. All four must hold. -/
namespace Talmud.HouseForTheEldestSonsWedding
open Catalog

def words : List String := ["אמר", "רבי", "חנינא", "המשיא", "אשה", "לבנו", "גדול", "בבית", "קנאו", "ודוקא", "גדול", "ודוקא", "בתולה", "ודוקא", "אשתו", "ראשונה", "ודוקא", "שהשיאו", "ראשון"]

abbrev acquiresHouse (eldest virgin firstWife firstMarried : Bool) : Bool := eldest && virgin && firstWife && firstMarried

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 1).take 2 = ["רבי", "חנינא"]) else
  false

theorem textualCase (e v f m : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 3).take 6 = ["המשיא", "אשה", "לבנו", "גדול", "בבית", "קנאו"]) ∧
    (acquiresHouse e v f m = true → e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases v <;> cases f <;> cases m <;> decide

theorem consequence (e v f m : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 9).take 10 = ["ודוקא", "גדול", "ודוקא", "בתולה", "ודוקא", "אשתו", "ראשונה", "ודוקא", "שהשיאו", "ראשון"]) ∧
    (acquiresHouse e v f m = true ↔ e = true ∧ v = true ∧ f = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases v <;> cases f <;> cases m <;> decide

end Talmud.HouseForTheEldestSonsWedding
