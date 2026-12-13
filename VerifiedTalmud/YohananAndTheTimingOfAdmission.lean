import VerifiedTalmud.Catalog
/-! 8:3:2. In the teaching Rabbi Yoḥanan cites, assume a surcharge smaller than the principal. Moving the confession past the arrival of witnesses raises the cash payment precisely for a claim of theft. The guilt offering is separate. Since the fifth is credited within the double payment, the difference from the earlier payment and the fifth together equal one principal. This comparison does not assume a particular rounding rule. -/
namespace Talmud.YohananAndTheTimingOfAdmission
open Catalog

def words : List String := ["הלכה:", "אָמַר", "לַשּׁוֹאֵל.", "אֵיכָן", "שׁוֹרִי", "כול׳.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "וְתַנֵּי", "כֵן.", "טְעָנוֹ", "טַעֲנַת", "אָבוּד", "וְנִשְׁבָּע", "לוֹ", "וְהוֹדָה.", "בֵּין", "עַד", "שֶׁלֹּא", "בָאוּ", "הָעֵדִים", "בֵּין", "מִשֶׁבָּאוּ", "הָעֵדִים", "מְשַׁלֵּם", "קֶרֶן", "וָחוֹמֶשׁ", "וְאָשָׁם.", "טְעָנוֹ", "טַעֲנַת", "גַּנָּב", "וְנִשְׁבָּע", "לוֹ", "וְהוֹדָה.", "עַד", "שֶׁלֹּא", "בָאוּ", "עֵדִים", "מְשַׁלֵּם", "קֶרֶן", "וָחוֹמֶשׁ", "וְאָשָׁם.", "וְאִם", "מִשֶׁבָּאוּ", "עֵדִים", "מְשַׁלֵּם", "תַּשְׁלוּמֵי", "כֶפֶל", "וְאָשָׁם", "וְחוּמְשׁוֹ", "עוֹלֶה", "לוֹ", "מִתּוֹךְ", "כְּפֵילוֹ.", "דִּבְרֵי", "רִבִּי", "יַעֲקֹב.", "אָמְרוּ", "לוֹ", "לְרִבִּי", "יַעֲקֹב.", "אֵיכָן", "מָצִינוּ", "אָשָׁם", "בְּלֹא", "חוֹמֶשׁ.", "אָמַר", "לָהֶן.", "אִם", "נִשְׁבָּע", "וְנִשְׁבָּע", "וְנִשְׁבָּע", "הֲרֵי", "מָצִינוּ", "אָשָׁם", "בְּלֹא", "חוֹמֶשׁ.", "וְרַבָּנִין", "אָמְרִין.", "לַקֶּרֶן", "חוֹמְשִׁין", "אֵין", "לִשְׁבוּעוֹת", "חוֹמְשִׁין."]

def money (principal fifth : Nat) (theft after : Bool) :=
  if theft && after then principal + principal else principal + fifth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (p f : Nat) (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 6 = ["טְעָנוֹ", "טַעֲנַת", "אָבוּד", "וְנִשְׁבָּע", "לוֹ", "וְהוֹדָה."] ∧
     (words.drop 17).take 12 = ["בֵּין", "עַד", "שֶׁלֹּא", "בָאוּ", "הָעֵדִים", "בֵּין", "מִשֶׁבָּאוּ", "הָעֵדִים", "מְשַׁלֵּם", "קֶרֶן", "וָחוֹמֶשׁ", "וְאָשָׁם."] ∧
     (words.drop 29).take 6 = ["טְעָנוֹ", "טַעֲנַת", "גַּנָּב", "וְנִשְׁבָּע", "לוֹ", "וְהוֹדָה."]) ∧
    (f < p → (money p f t false < money p f t true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> simp [money] <;> omega

theorem consequence (p f : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 43).take 12 = ["וְאִם", "מִשֶׁבָּאוּ", "עֵדִים", "מְשַׁלֵּם", "תַּשְׁלוּמֵי", "כֶפֶל", "וְאָשָׁם", "וְחוּמְשׁוֹ", "עוֹלֶה", "לוֹ", "מִתּוֹךְ", "כְּפֵילוֹ."]) ∧
    (f ≤ p → money p f true true - money p f true false + f = p) := by
  refine ⟨by decide, ?_⟩
  simp [money] <;> omega

end Talmud.YohananAndTheTimingOfAdmission
