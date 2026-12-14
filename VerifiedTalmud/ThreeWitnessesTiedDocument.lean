import VerifiedTalmud.Catalog
/-! 81b:21. A true flag marks the third witness of a tied document. The chain of inquiry names Rav Hamnuna and Rav Adda bar Ahavah, whose namesakes are not distinguished here. The answer separates the third witness from the others by its origin alone. -/
namespace Talmud.ThreeWitnessesTiedDocument
open Catalog

def words : List String := ["אמר", "ליה", "אף", "לדידי", "קשיא", "לי", "ושאילתיה", "לרב", "המנונא", "ורב", "המנונא", "לרב", "אדא", "בר", "אהבה", "וא\"ל", "הנח", "לשלשה", "במקושר", "דלאו", "דאורייתא"]

abbrev biblical (thirdOfTied : Bool) := !thirdOfTied

theorem textualCase (t : Bool) :
    ((words.drop 16).take 5 = ["הנח", "לשלשה", "במקושר", "דלאו", "דאורייתא"]) ∧
    (biblical t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 2).take 4 = ["אף", "לדידי", "קשיא", "לי"]) ∧
    (biblical a = biblical b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThreeWitnessesTiedDocument
