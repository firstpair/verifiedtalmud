import VerifiedTalmud.Catalog
/-! 2:2:2. Read the conclusion of the first analogy directly from the vocalized text. Compare the repeated lemma and the conclusion drawn from the second biblical analogy. -/
namespace Talmud.TwoVerbalAnalogiesForNeshilah
open Catalog

def words : List String := ["הלכה:", "נִשְׁמַט", "הַבַּרְזֶל", "מִקַּתּוֹ", "כול׳.", "מַה", "טַעֲמָא", "דְרִבִּי", "נֶאֱמַר", "כָּאן", "נְשִׁילָה", "וְנֶאֱמַר", "לְהַלָּן", "כִּי", "יִשַּׁל", "זֵיתֶיךָ.", "מַה", "נְשִׁילָה", "שֶׁנֶּאֶמְרָה", "לְהַלָּן", "נְשִׁירָה", "אַף", "כָאן", "נְשִׁירָה.", "מַה", "טַעֲמוֹן", "דְּרַבָּנִין.", "נֶאֱמַר", "כָּאן", "נְשִׁילָה", "וְנֶאֱמַר", "לְהַלָּן", "וְנָשַׁל", "יְי", "אֱלֹהֶיךָ", "אֶת", "הַגּוֹיִם", "הָאֵל", "מִפָּנֶיךָ", "וגו׳.", "מַה", "נְשִׁילָה", "שֶׁנֶּאֶמְרָה", "לְהַלָּן", "מַכָּה", "אַף", "כָאן", "מַכָּה."]

abbrev lemmaAt (n : Nat) := (words.drop n).take 1
abbrev conclusion (n : Nat) := (words.drop n).take 4

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 1 = ["דְרִבִּי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 3 = ["מַה", "טַעֲמָא", "דְרִבִּי"] ∧
     (words.drop 13).take 3 = ["כִּי", "יִשַּׁל", "זֵיתֶיךָ."] ∧
     (words.drop 16).take 8 = ["מַה", "נְשִׁילָה", "שֶׁנֶּאֶמְרָה", "לְהַלָּן", "נְשִׁירָה", "אַף", "כָאן", "נְשִׁירָה."]) ∧
    (conclusion 20 = ["נְשִׁירָה","אַף","כָאן","נְשִׁירָה."]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 24).take 3 = ["מַה", "טַעֲמוֹן", "דְּרַבָּנִין."] ∧
     (words.drop 40).take 8 = ["מַה", "נְשִׁילָה", "שֶׁנֶּאֶמְרָה", "לְהַלָּן", "מַכָּה", "אַף", "כָאן", "מַכָּה."]) ∧
    (lemmaAt 10 = lemmaAt 29 ∧ conclusion 44 = ["מַכָּה","אַף","כָאן","מַכָּה."] ∧ conclusion 20 ≠ conclusion 44) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoVerbalAnalogiesForNeshilah
