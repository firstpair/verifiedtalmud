import VerifiedTalmud.Catalog
/-! 8a:18. The flags record labor pains and a birth. The shared term for withholding is taught in bar Kappara’s name. The model covers the image only. -/
namespace Talmud.WithheldRainLabor
open Catalog

def words : List String := ["אמר", "ריש", "לקיש", "מאי", "דכתיב", "(דברים", "יא,", "יז)", "ועצר", "את", "השמים", "בשעה", "שהשמים", "נעצרין", "מלהוריד", "(טל", "ומטר)", "דומה", "לאשה", "שמחבלת", "ואינה", "יולדת", "והיינו", "דאמר", "ריש", "לקיש", "משום", "בר", "קפרא", "נאמרה", "עצירה", "בגשמים", "ונאמרה", "עצירה", "באשה"]

abbrev fruitless (pains birth : Bool) := pains && !birth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «bar-kappara» then decide ((words.drop 27).take 2 = ["בר", "קפרא"]) else
  false

theorem textualCase (p b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 17).take 5 = ["דומה", "לאשה", "שמחבלת", "ואינה", "יולדת"]) ∧
    (fruitless p b = true ↔ p = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

theorem consequence (p b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 29).take 6 = ["נאמרה", "עצירה", "בגשמים", "ונאמרה", "עצירה", "באשה"]) ∧
    (fruitless p b = false ↔ p = false ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.WithheldRainLabor
