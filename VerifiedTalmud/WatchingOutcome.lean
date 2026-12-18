import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WatchingOutcome
open Catalog
set_option autoImplicit false

def waited (p : Person) (r l d : Nat) := p=«rabbi-elazar-b-pedat» ∧ (r<l ∧ l≤d)

def attribution6 : List String := ["אָמַר", "רִבִּי", "אֶלְעָזָר.", "הוֹלְכִין", "אַחַר", "שְׁמִיעַת", "בַּת", "קוֹל.", "מַה", "טַעַם.", "וְאָזְנֶיךָ", "תִּשְׁמַעְנָה", "דָבָר", "מֵאַחֲרֶיךָ", "לֵאמֹר", "זֶה", "הַדֶּרֶךְ", "לְכוּ", "בוֹ.", "רִבִּי", "לָעְזָר", "עָאַל", "לְפוֹנִיֵיהּ.", "אֲתַא", "אֶבְטָיוֹנָה", "דְּרוֹמָאֵי", "וַאֲקוֹמֵיהּ", "מֵאֲחֹרֵיהּ", "וִיתַב", "לֵיהּ.", "אֲמַר.", "הָכֵין", "כָּל", "עַמָּא", "לָא", "אַקִּים", "לְבַר", "נַשׁ", "אֶלָּא", "לִי.", "לֵית", "אֶיפְשַׁר", "דַּאֲנָא", "נְפִיק", "מִיכָּא", "עַד", "דְּנֵידַע", "מַה", "הֲוֵי", "בְסוֹפֵיהּ.", "וַהֲוָה", "תַמָּן", "חִיוִי.", "שָׂרִי", "נְפִיק", "וִיהַב", "לֵיהּ", "עַד", "דוּ", "תַמָּן", "אֲחַת", "דְּרִיבוֹי.", "וְקָרָא", "עָלוֹי", "וְאֶתֵּן", "אָדָם", "תַּחְתֶּיךָ", "וגו׳."]

def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((attribution6.drop 10).take 4 = ["וְאָזְנֶיךָ", "תִּשְׁמַעְנָה", "דָבָר", "מֵאַחֲרֶיךָ"]) else
  false

theorem order (r l d : Nat) (h : waited «rabbi-elazar-b-pedat» r l d) : (participant «isaiah» = true) ∧
    (r<d ∧ d-r=(l-r)+(d-l)) := by
  refine ⟨by decide, ?_⟩
  unfold waited at *
  grind

theorem test (r l d : Nat) (h : waited «rabbi-elazar-b-pedat» r l d) (k : d=r+1) : (participant «isaiah» = true) ∧
    (l=d ∧ l=r+1) := by
  refine ⟨by decide, ?_⟩
  unfold waited at *
  grind

end Talmud.WatchingOutcome
