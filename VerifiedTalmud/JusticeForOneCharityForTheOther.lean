import VerifiedTalmud.Catalog
/-! 6b:10. The flags mark that the money was restored to its owner and that the stolen item was taken from the thief. Justice for the one, charity for the other. The flags mark that the judge paid from his house and that he adjudicated rightly. The ruling is justice and charity even if he paid nothing. -/
namespace Talmud.JusticeForOneCharityForTheOther
open Catalog

def words : List String := ["קשיא", "ליה", "לרבי", "האי", "לכל", "עמו", "לעניים", "מיבעי", "ליה", "אלא", "(רבי", "אומר)", "אע\"פ", "שלא", "שילם", "מתוך", "ביתו", "זהו", "משפט", "וצדקה", "משפט", "לזה", "וצדקה", "לזה", "משפט", "לזה", "שהחזיר", "לו", "ממונו", "וצדקה", "לזה", "שהוציא", "גזילה", "מתחת", "ידו"]

abbrev justiceAndCharity (restoredToOwner removedFromThief : Bool) : Bool := restoredToOwner && removedFromThief
abbrev counts (paidFromHome adjudicated : Bool) : Bool := adjudicated

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["קשיא", "ליה", "לרבי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 20).take 4 = ["משפט", "לזה", "וצדקה", "לזה"]) ∧
    (justiceAndCharity true true = true ∧ justiceAndCharity r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 12).take 5 = ["אע\"פ", "שלא", "שילם", "מתוך", "ביתו"]) ∧
    (counts false true = true ∧ counts p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.JusticeForOneCharityForTheOther
