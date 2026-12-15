import VerifiedTalmud.Catalog
/-! 151a:1. The first flag marks the seller’s request, the second the buyer’s presence. The deed binds only the seller, so his request is enough. Once the buyer takes possession of the land, a written deed is acquired with it wherever it is. -/
namespace Talmud.DeedWrittenWithoutTheBuyer
open Catalog

def words : List String := ["כותבין", "שטר", "למוכר", "ואע\"פ", "שאין", "לוקח", "עמו", "כיון", "שהחזיק", "זה", "בקרקע", "נקנה", "שטר", "כל", "מקום", "שהוא", "וזו", "היא", "ששנינו", "נכסים", "שאין", "להן", "אחריות", "נקנין", "עם", "הנכסים", "שיש", "להן", "אחריות", "בכסף", "ובשטר", "ובחזקה"]

abbrev mayWrite (sellerAsks buyerPresent : Bool) : Bool := sellerAsks || buyerPresent
abbrev acquired (tookLand deedWritten : Bool) : Bool := tookLand && deedWritten

theorem textualCase (b : Bool) :
    ((words.drop 0).take 7 = ["כותבין", "שטר", "למוכר", "ואע\"פ", "שאין", "לוקח", "עמו"]) ∧
    (mayWrite true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (w : Bool) :
    ((words.drop 7).take 9 = ["כיון", "שהחזיק", "זה", "בקרקע", "נקנה", "שטר", "כל", "מקום", "שהוא"]) ∧
    (acquired true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DeedWrittenWithoutTheBuyer
