import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5:1:6. The flags mark that the priest uses his own hand and that it is full. Even one whose hand held four qab takes by his own hand. The large hand held about four qab, the small one only two olives; both measures are positive and each is valid for its priest. -/
namespace Talmud.BigHandAndSmallHand
open Catalog

def words : List String := ["הַגָּדוֹל", "לְפִי", "גוֹדְלוֹ.", "אֲפִילוּ", "כְּבֶן", "קִמְחִית", "שֶׁהָיְתָה", "יָדוֹ", "מַחֲזֶקֶת", "כְּאַרְבָּעַת", "קַבִּין.", "וְהַקָּטָן", "לְפִי", "קוֹטְנוֹ.", "אֲפִילוּ", "כְּבֶן", "גַּמְלָא", "שֶׁלֹּא", "הָיתָה", "יָדוֹ", "מַחֲזֶקֶת", "אֶלָּא", "כִשְׁנֵי", "זֵתִים."]

abbrev validHandful (ownHand fullHand : Bool) : Bool := ownHand && fullHand
abbrev compare (bigQab smallOlives : Nat) : Bool := bigQab > 0 && smallOlives > 0


def participant (p : Person) : Bool :=
  if p = «ben-qimhit-handful» then decide ((words.drop 4).take 2 = ["כְּבֶן", "קִמְחִית"]) else
  if p = «ben-gamla-handful» then decide ((words.drop 15).take 2 = ["כְּבֶן", "גַּמְלָא"]) else
  false

theorem textualCase (f : Bool) :
    (participant «ben-qimhit-handful» = true ∧
     participant «ben-gamla-handful» = true) ∧
    (((words.drop 6).take 5 = ["שֶׁהָיְתָה", "יָדוֹ", "מַחֲזֶקֶת", "כְּאַרְבָּעַת", "קַבִּין."]) ∧
    (validHandful true f = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (participant «ben-qimhit-handful» = true ∧
     participant «ben-gamla-handful» = true) ∧
    (((words.drop 17).take 7 = ["שֶׁלֹּא", "הָיתָה", "יָדוֹ", "מַחֲזֶקֶת", "אֶלָּא", "כִשְׁנֵי", "זֵתִים."]) ∧
    (compare 4 2 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BigHandAndSmallHand
