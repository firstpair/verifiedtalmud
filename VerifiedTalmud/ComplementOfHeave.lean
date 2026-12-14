import VerifiedTalmud.Catalog
/-! 6:1:8. The first flag says the produce is a complement paid for heave eaten in error; the second that it is offered as principal and fifth. Such a payment cannot be made from it. The first flag says the produce is a complement; the second that it is dough. Complement dough is exempt; Rebbi Simeon and Rebbi Yose, tannaim of this baraita, agree. -/
namespace Talmud.ComplementOfHeave
open Catalog

def words : List String := ["תַּנֵּי", "תַּשְׁלוּמֵי", "תְרוּמָה", "אֵין", "מְשַׁלְּמִין", "מֵהֶן", "קֶרֶן", "וְחוֹמֶשׁ", "וְאֵין", "מְשַׁלְּמִין", "עֲלֵיהֶן", "קֶרֶן", "וְחוֹמֶשׁ", "וְאֵין", "חַיָיבִין", "בְּחַלָּה", "וְאֵין", "הַיָּדַיִם", "פּוֹסְלוֹת", "בִּטְבוּל", "יוֹם", "כְּדֶרֶךְ", "שֶׁפּוֹסְלוֹת", "בְּחוּלִין.", "וְאוּף", "רִבִּי", "שִׁמְעוֹן", "וְרִבִּי", "יוֹסֵי", "מוֹדֶה", "בָהּ."]

abbrev usableForPayment (isComplement forPrincipalAndFifth : Bool) : Bool := !(isComplement && forPrincipalAndFifth)
abbrev hallahDue (isComplement isDough : Bool) : Bool := isDough && !isComplement

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 24).take 3 = ["וְאוּף", "רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 27).take 3 = ["וְרִבִּי", "יוֹסֵי", "מוֹדֶה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 5 = ["אֵין", "מְשַׁלְּמִין", "מֵהֶן", "קֶרֶן", "וְחוֹמֶשׁ"]) ∧
    (usableForPayment true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 3 = ["וְאֵין", "חַיָיבִין", "בְּחַלָּה"]) ∧
    (hallahDue true d = false ∧ hallahDue false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ComplementOfHeave
