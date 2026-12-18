import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PrayerEndCustoms
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 1:6:3.
MODELING: Compare the recognized initial periods after Sabbath and on the stated fast days using a common elapsed clock. Exclude the endpoint and avoid the disputed translation of the next day-name. -/

def sabbath (t : Nat) (sederEnd : Nat) := t<sederEnd

def fast (t : Nat) (fastEnd : Nat) := t<fastEnd

def attribution3 : List String := ["נַשְׁיָיא", "(דִנְהִיגָן)", "[דִנְהִגִין]", "דְּלָא", "לְמֵיעֲבַד", "עוֹבְדָא", "בְפוּקֵי", "שׁוּבְתָא", "אֵינוֹ", "מִנְהָג.", "עַד", "דְּיִתְפְּנֵי", "סִידְרָא", "מִנְהָג.", "בַּתְּרִיָיא", "וּבַחֲמִשְׁתָּא", "אֵינוֹ", "מִנְהָג.", "עַד", "דְּיִתְפַּנֵּי", "תַעֲנִיתָא", "[מִנְהָג].", "בְּיוֹמָא", "דַעֲרוּבְתָא", "אֵינוֹ", "מִנְהָג.", "מִן", "מִנְחָה", "וּלְעֵיל", "[מִנְהָג].", "בְּיוֹמָא", "דְיַרְחָא", "מִנְהָג.", "אָמַר", "רִבִּי", "זְעוּרָה.", "נַשְׁיָיא", "דִנְהִגָן", "דְּלָא", "לְמִישְׁתַּיָיא", "מִן", "דְּאָב", "עֲלִיל", "מִנְהָג.", "שֶׁבּוֹ", "פָּסְקָה", "אֶבֶן", "שְׁתִיָיה.", "מַה", "טַעֲמָא", "כִּי", "הַשָּׁתוֹת", "יֵהָרֵסוּן."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution3.drop 34).take 2 = ["רִבִּי", "זְעוּרָה."]) else
  false

theorem unequalEndpoints (t : Nat) (sederEnd : Nat) (fastEnd : Nat) : (participant «rav-zera» = true) ∧
    (fast t fastEnd ∧ ¬sabbath t sederEnd ↔ sederEnd≤t ∧ t<fastEnd) := by
  refine ⟨by decide, ?_⟩
  unfold sabbath fast at *
  grind

theorem universalCoincidence (sederEnd : Nat) (fastEnd : Nat) : (participant «rav-zera» = true) ∧
    ((∀ u, sabbath u sederEnd ↔ fast u fastEnd) → sederEnd=fastEnd) := by
  refine ⟨by decide, ?_⟩
  unfold sabbath fast
  intro h
  have := h sederEnd
  have := h fastEnd
  grind

end Talmud.PrayerEndCustoms
