import VerifiedTalmud.Catalog
/-! 1:1:12. Rebbi Jehudah bar Pazi (taken as rabbi-yehudah-b-pazi, the Hebrew writes יודה בר פזי) adds one who strangles as an offense of its own; base is the count before his addition. The verse “his blood in a human” counts blood kept within the person as shed; flags: blood spilled outside, blood within the body. -/
namespace Talmud.StranglingCountedOnItsOwn
open Catalog

def words : List String := ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "מוֹסִיף", "בְּחוֹנְקוֹ.", "מִפְּנֵי", "עַצְמוֹ.", "מַה", "טַעַם.", "כִּי", "דָם", "בָּאָדָם."]

abbrev offenses (base : Nat) (strangling : Bool) : Nat := if strangling then base + 1 else base
abbrev bloodshed (spilled within : Bool) : Bool := spilled || within

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 1).take 3 = ["יוּדָה", "בַּר", "פָּזִי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 0).take 5 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "מוֹסִיף"]) ∧
    (offenses 1 true = 2 ∧ offenses 1 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 8).take 5 = ["מַה", "טַעַם.", "כִּי", "דָם", "בָּאָדָם."]) ∧
    (bloodshed a true = true ∧ bloodshed false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.StranglingCountedOnItsOwn
