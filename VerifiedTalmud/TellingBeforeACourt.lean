import VerifiedTalmud.Catalog
/-! 4:1:22. The first flag says the witness failed to tell, the second that the denial was before a court. Rebbi Ismael derives “telling, telling”: as the other telling is before a court, so here. Same flags. Outside a court the witness does not bring the sacrifice. -/
namespace Talmud.TellingBeforeACourt
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "וְנָשָׂא", "עֲווֹנוֹ.", "קָרְבָּן.", "מְנָלָן", "בֵּית", "דִּין.", "הֲגָדָה", "הֲגָדָה.", "מָה", "הֲגָדָה", "שֶׁנֶּאֱמַר", "לְהַלָּן", "בֵּית", "דִּין", "אַף", "כָּאן", "בֵּית", "דִּין."]

abbrev bringsSacrifice (failedToTell beforeCourt : Bool) : Bool := failedToTell && beforeCourt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["רִבִּי", "יִשְׁמָעֵאל."]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 6 = ["מָה", "הֲגָדָה", "שֶׁנֶּאֱמַר", "לְהַלָּן", "בֵּית", "דִּין"]) ∧
    (bringsSacrifice f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 17).take 3 = ["אַף", "כָּאן", "בֵּית"]) ∧
    (bringsSacrifice f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TellingBeforeACourt
