import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SingleSanction
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:1:6.
MODELING: Nathan bar Hoshiah favors payment in the overlap case. Separate his priority argument from the one-sanction limit. -/

def limit (monetary : Prop) (other : Prop) (competing : Prop) := competing → ¬(monetary ∧ other)

def priorityRule (p : Person) (monetary : Prop) (competing : Prop) := p=«rebbi-nathan-b-hoshaiah» ∧ (competing → monetary)

def attribution6 : List String := ["נָתָן", "בַּר", "הוֹשַׁעְיָה", "אָמַר", "כָּאן", "בְנַעֲרָה", "כָּאן", "בְּבוֹגֶרֶת.", "נַעֲרָה", "יֵשׁ", "לָהּ", "קְנָס", "וְאֵין", "לָהּ", "מֶכֶר.", "בּוֹגֶרֶת", "אֵין", "לָהּ", "לֹא", "מֶכֶר", "וְלֹא", "קְנָס", "וְאֵין", "לָהּ", "בּוֹשֶׁת", "וּפְגָם.", "רַבָּנִין", "דְּקֵיסָרִין", "אָמְרִין", "תִּיפְתָּר", "שֶׁפִּיתְּתוֹ", "אוֹ", "שֶׁמָּחֲלָה", "לוֹ.", "סָבַר", "נָתָן", "בַּר", "הוֹשַׁעְיָה", "לְמָקוֹם", "מַכּוֹת", "וְתַשְׁלוּמִין", "מְשַׁלֵּם", "וְאֵינוֹ", "לוֹקֶה.", "וְיִלְקֶה", "וִישַׁלֵּם.", "כְּדֵי", "רִשְׁעָתוֹ.", "רִשְׁעָה", "אַחַת", "אַתָּה", "מְחַיְיבוֹ.", "וְאֵי", "אַתָּה", "מְחַיְיבוֹ", "שְׁתֵּי", "רִשְׁעָיוֹת.", "וְיִלְקֶה", "וְלֹא", "יְשַׁלֵּם.", "מִן", "עֵדִים", "זוֹמְמִין.", "מַה", "עֵדִים", "זוֹמְמִין", "מְשַׁלְּמִין", "וְאֵינָן", "לוֹקִין.", "אַף", "הָכָא", "מְשַׁלֵּם", "וְאֵינוֹ", "לוֹקֶה.", "אָמַר", "רִבִּי", "יוֹנָה", "טַעֲמָא", "דְנָתָן", "בַּר", "הוֹשַׁעְיָה", "וְהִפִּילוֹ", "הַשּׁוֹפֵט", "וְהִכָּהוּ", "לְפָנָיו", "אֶת", "שֶׁמַּכּוֹתָיו", "יוֹצְאוֹת", "בּוֹ", "יְדֵי", "רִשְׁעוֹ", "יַצָא", "זֶה", "שֶׁאוֹמֵר", "לוֹ", "עֲמוֹד", "וְשַׁלֵּם."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((attribution6.drop 75).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem combiningGrounds (monetary : Prop) (other : Prop) (competing : Prop) : (participant «rabbi-yonah» = true) ∧
    (competing → limit monetary other competing → priorityRule «rebbi-nathan-b-hoshaiah» monetary competing → monetary ∧ ¬other) := by
  refine ⟨by decide, ?_⟩
  unfold limit priorityRule at *
  grind

theorem underdeterminedByLimit (competing : Prop) : (participant «rabbi-yonah» = true) ∧
    (competing → limit True False competing ∧ limit False True competing ∧ ¬priorityRule «rebbi-nathan-b-hoshaiah» False competing) := by
  refine ⟨by decide, ?_⟩
  unfold limit priorityRule at *
  grind

end Talmud.SingleSanction
