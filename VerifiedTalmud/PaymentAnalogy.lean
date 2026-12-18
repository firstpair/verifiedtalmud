import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PaymentAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:1:5.
MODELING: The explanation given for Lakish by analogy across two classes of liabilities. Model only their exclusion of an additional monetary claim. -/

def first (primary : Prop) (payment : Prop) := primary → ¬payment

def analogy (p : Person) (secondary : Prop) (payment : Prop) := p=«rabbi-shimon-b-lakish» ∧ (secondary → ¬payment)

def attribution5 : List String := ["רִבִּי", "אִימִּי", "בַּבְלַיָיא", "בְשֵׁם", "רַבָּנִין", "דְּתַמָּן", "טַעֲמָא", "דְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "רָשָׁע", "רָשָׁע.", "נֶאֱמַר", "רָשָׁע", "בִּמְחוּיְיבֵי", "מִיתוֹת.", "וְנֶאֱמַר", "רָשָׁע", "בִּמְחוּיְיבֵי", "מַכּוֹת.", "מַה", "רָשָׁע", "שֶׁנֶּאֱמַר", "בִּמְחוּיְיבֵי", "מִיתוֹת", "אֵין", "מָמוֹן", "אֶצֶל", "מִיתָה.", "אוּף", "רָשָׁע", "שֶׁנֶּאֱמַר", "בִּמְחוּיְיבֵי", "מֵכּוֹת", "אֵין", "מָמוֹן", "אֶצֶל", "מַכּוֹת."]

def participant (p : Person) : Bool :=
  if p = «rebbi-immi-the-babylonian» then decide ((attribution5.drop 0).take 3 = ["רִבִּי", "אִימִּי", "בַּבְלַיָיא"]) else
  false

theorem extensionCase (primary : Prop) (secondary : Prop) (payment : Prop) : (participant «rebbi-immi-the-babylonian» = true) ∧
    (first primary payment ∧ ¬analogy «rabbi-shimon-b-lakish» secondary payment ↔ payment ∧ secondary ∧ ¬primary) := by
  refine ⟨by decide, ?_⟩
  unfold first analogy at *
  grind

theorem combinedScope (primary : Prop) (secondary : Prop) (payment : Prop) : (participant «rebbi-immi-the-babylonian» = true) ∧
    (first primary payment ∧ analogy «rabbi-shimon-b-lakish» secondary payment ↔ (primary ∨ secondary → ¬payment)) := by
  refine ⟨by decide, ?_⟩
  unfold first analogy at *
  grind

end Talmud.PaymentAnalogy
