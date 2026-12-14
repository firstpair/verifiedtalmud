import VerifiedTalmud.Catalog
/-! 9:6:2. The first flag says the substitute is of a reparation offering, the second that it is treated like the Pesaḥ. Whether it is offered depends on that comparison. The first flag says the offering is a Pesaḥ, the second that it was offered in the morning. A Pesaḥ offered in the morning is no Pesaḥ; an elevation offering offered then remains one. Rebbi Yose of this Amoraic discussion is identified with Rabbi Yose bar Zevida by the project’s assumed convention. -/
namespace Talmud.PesachSacrificedInTheMorning
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "יוּדָן", "בָּעֵי.", "אָף", "בִּתְמוּרַת", "אָשָׁם", "כֵּן.", "תְּמוּרַת", "אָשָׁם", "קְרֵיבָה", "וּתְמוּרַת", "אָשָׁם", "אֵינָהּ", "קְרֵיבָה.", "אָמַר", "רִבִּי", "יּוֹסֵה.", "פֶּסַח", "שֶׁהִקְרִיבָהּ", "[בְּשַׁחֲרִית]", "אֵינָהּ", "פֶּסַח.", "עוֹלָה", "שֶׁהִקְרִיבָהּ", "בְּשַׁחֲרִית", "עוֹלָה", "הִיא."]

abbrev substituteOffered (ofReparation likePesach : Bool) := !ofReparation || likePesach
abbrev validAsDesignated (isPesach morning : Bool) := !(isPesach && morning)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 1).take 3 = ["רִבִּי", "יוּדָן", "בָּעֵי."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 15).take 3 = ["אָמַר", "רִבִּי", "יּוֹסֵה."]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 8).take 6 = ["תְּמוּרַת", "אָשָׁם", "קְרֵיבָה", "וּתְמוּרַת", "אָשָׁם", "אֵינָהּ"]) ∧
    (substituteOffered true l = l ∧ substituteOffered false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p m : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 23).take 4 = ["עוֹלָה", "שֶׁהִקְרִיבָהּ", "בְּשַׁחֲרִית", "עוֹלָה"]) ∧
    (validAsDesignated p m = false ↔ p = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

end Talmud.PesachSacrificedInTheMorning
