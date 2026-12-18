import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PairedExemptions
open Catalog
set_option autoImplicit false

def cases (p : Person) (e h b : Prop) := p=«rebbi-abba-b-rebbi-mamal» ∧ (e ∧ ¬h ∧ b ∨ ¬e ∧ h ∧ ¬b)

def attribution6 : List String := ["רִבִּי", "בָּא", "בַּר", "מָמָל", "בָּעֵי.", "הַגַּע", "עַצְמָךְ", "שֶׁבָּא", "עָלֶיהָ", "שׁוֹגֵג.", "הֲרֵי", "הִיא", "נִסְקֶלֶת", "עַל", "יָדָיו", "וְהוּא", "פָטוּר.", "רִבִּי", "שִׁמְעוֹן", "בָּעֵי.", "הַגַּע", "עַצְמָךְ", "שֶׁחָרַשׁ", "בָּהּ", "בַּשַּׁבָּת.", "הֲרֵי", "הוּא", "נִסְקַל", "עַל", "יָדָהּ", "וְהִיא", "פְטוּרָה.", "לֵית", "לָךְ", "אֶלָּא", "כְהָדָא", "דָּמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "כַּסְפָּם", "וּזְהָבָם", "עָשׂוּ", "לָהֶם", "עֲצַבִּים", "לְמַעַן", "יִכָּרֵתוּן", "אֵין", "כָּתוּב", "כָּאן", "אֶלָּא", "לְמַעַן", "יִכָּרֵת.", "כְּאִינָּשׁ", "דָּמַר.", "שְׁחִיק", "טִימַיָיה", "דְפַלָּן.", "דְּאַפִּיק", "בְּרֵיהּ", "לְעַבְדָּא", "בִישָׁא."]

def participant (p : Person) : Bool :=
  if p = «simeon-paired-exemptions» then decide ((attribution6.drop 17).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution6.drop 37).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק."]) else
  if p = «hoshea-(the-prophet)» then decide ((attribution6.drop 42).take 5 = ["כַּסְפָּם", "וּזְהָבָם", "עָשׂוּ", "לָהֶם", "עֲצַבִּים"]) else
  false

theorem contrast (e h b : Prop) (x : cases «rebbi-abba-b-rebbi-mamal» e h b) : (participant «simeon-paired-exemptions» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «hoshea-(the-prophet)» = true) ∧
    ((h ↔ ¬b) ∧ (e ↔ b)) := by
  refine ⟨by decide, ?_⟩
  unfold cases at *
  grind

theorem reverse (e h b : Prop) (x : cases «rebbi-abba-b-rebbi-mamal» e h b) : (participant «simeon-paired-exemptions» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «hoshea-(the-prophet)» = true) ∧
    (cases «rebbi-abba-b-rebbi-mamal» (¬e) b h ∧ ¬cases «rebbi-abba-b-rebbi-mamal» (¬e) h b) := by
  refine ⟨by decide, ?_⟩
  unfold cases at *
  grind

end Talmud.PairedExemptions
