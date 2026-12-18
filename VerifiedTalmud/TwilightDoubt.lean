import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwilightDoubt
open Catalog
set_option autoImplicit false

def resolved (p : Person) (b d w : Prop) := p=«rebbi-mattaniah» ∧ ((d → b) ∧ w)

def attribution14 : List String := ["אָכַל", "סְפֵק", "כְּזַיִת", "וְאֵין", "יָדוּעַ", "אִם", "בְּיוֹם", "הַכִּיפּוּרִים", "אֲכָלוֹ", "אִם", "קוֹדֶם", "יוֹם", "הַכִּיפּוּרִים", "אֲכָלוֹ.", "סְפֵק", "כַּפָּרָה", "כִיפֵּר.", "אִם", "בְּיוֹם", "הַכִּיפּוּרִים", "אֲכָלוֹ", "אִם", "לְאַחַר", "יוֹם", "הַכִּיפּוּרִים", "אֲכָלוֹ.", "חֲבֵרַיָיא", "אָמְרִין.", "סְפֵק", "כַּפָּרָה", "כִיפֵּר.", "אָמַר", "רִבִּי", "מַתַּנְיָיה.", "לְעוֹלָם", "אֵין", "סְפֵק", "כַפָּרָה", "מְכַפֵּר", "אֶלָּא", "עַל", "מִינֵי", "דָמִים.", "מַתְנִיתָא", "מְסַיְיעָא", "לַחֲבֵרַיָיה.", "שַׁבָּת", "וְיוֹם", "הַכִּיפּוּרִים", "וְעָשָׂה", "מְלָאכָה", "בֵּין", "הַשְּׁמָשׁוֹת.", "מַה", "נַפְשָׁךְ.", "יוֹם", "הַכִּיפּוּרִים", "הוּא", "כִיפֵּר.", "חוֹל", "הוּא", "מוּתָּר.", "וְהָתַנֵּי", "וְאָכַל.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "בַּאֲכִילַת", "הֵיתֵר."]

def participant (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution14.drop 65).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem difference (b w : Prop) : (participant «rebbi-yose-b-rebbu-abun» = true) ∧
    ((resolved «rebbi-mattaniah» True True w ∧ ¬ resolved «rebbi-mattaniah» b True w) ↔ w ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  unfold resolved at *
  grind

theorem weekday (b d : Prop) : (participant «rebbi-yose-b-rebbu-abun» = true) ∧
    ((¬ resolved «rebbi-mattaniah» b d True ∧ ¬ resolved «rebbi-mattaniah» b d False) ↔ d ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  unfold resolved at *
  grind

end Talmud.TwilightDoubt
